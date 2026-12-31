# Repair of the communication condition `CommOk` of the search families (10 November 2026)

## 0. Status

* **Audit: written first (Sections 1–4), before any Lean file was edited.**
* **Repair: done** (Section 6). Full `lake build` passes (9779 jobs), the axiom audit passes
  (44398 theorems, no non-standard axiom), no `sorry`/`admit`/`native_decide`/new `axiom`.
  **No row changed status.** What is left: Section 7.

## 1. The defect

`MobilityMatters/Assemble/Search.lean` (before this repair):

```
def CommOk (c : Communication) (alg : SearchStrategy) (w w' : SearchInstance) : Prop :=
  SameShape w w' →
    ∀ r i s, alg.γ w r i s ≠ alg.γ w' r i s →
      ∃ j u, 0 ≤ u ∧ u ≤ s ∧
        Learns c alg.senders (alg.γ w r) j i u s ∧ (Found alg w j u ∨ Found alg w' j u)
```

The channel (`Learns`) is asked in the run of `w`, the discovery in the run of `w` or of
`w'`. `Admissible` asks `CommOkF` for every ordered pair of well-formed instances, so for
both orders: a robot whose movement differs between two instances must have received a
message **in each of the two runs**. With face-to-face or sender/receiver communication this
excludes the strategies in which the finder leaves its path to tell the others only in the
run in which it found the hidden point — the sender/receiver disk strategy of
[Georgiou2022Asymmetric] (the meeting point depends on the exit), see
`proof/disk-sender-speed.md` §7 and `sender_divergence_needs_meeting` in
`Survey/EvacuationRows/DiskSenderSpeed.lean`. `CommOkF` (faults) has the same shape, with
the news `NewsFor`. `MovingTarget.CommOk` (`Assemble/MovingTarget.lean`) has the same shape
too (`Learns … (alg.γ w)` and `Met alg w j v ∨ Met alg w' j v`).

## 2. `Learns` and the wireless case

`Learns .wireless S γ j i s t` unfolds to `Search.Wireless γ j i s t := s ≤ t`
(`Search/Domains.lean`), which **does not read the trajectories** `γ`. So for wireless
communication the run that carries the channel is irrelevant, and the old and the new
conditions are equivalent (to be proved as a lemma). `Learns .f2f` (`FaceToFace`: `j = i` or a
meeting in `[s, t]`) and `Learns .sr` (`FaceToFace`, or `j` a sender and `i` a receiver) do
read the trajectories: these are the cases the defect touches.

## 3. The sources

* [Czyzowicz2014Evacuating] (disk, `f2f` and wireless): "in the non-wireless (or local) model,
  communication is possible between robots which arrive at the same point (in the
  environment) at the same moment"; the robots "exchange the knowledge about the presence
  (or the absence) of the exit acquired through their previous movements".
* [Chuangpishit2020Triangles] (triangle and square, `f2f`): "a robot can communicate with
  another robot only when they meet"; "either a robot that found the exit must intercept
  other robot(s), or the trajectories of robots need to have a possibility of meeting so that
  information about the location of the exit can be shared".
* [Georgiou2022Asymmetric] (disk, `sr`): "The robots can always communicate F2F (when
  co-located). In addition, one of the robots is a Sender (i.e., can send messages
  wirelessly, but cannot receive messages from distance) and the other is a Receiver";
  Algorithm 1: the receiver that finds the exit goes to intercept the sender.

In each source the news travels **in the run in which it exists**: the finder meets (or, as a
sender, transmits to) the others in its own run. The hand-written conditions
`FaceToFaceComm`, `SenderReceiverComm` of `Survey/EvacuationDisk.lean` say exactly this (a
world `w₀ ∈ {w, w'}` carries both the discovery and the meeting). The intended reading of the
brief, `(Learns in w ∧ Found in w) ∨ (Learns in w' ∧ Found in w')`, matches them.

**A point the check raises (not repaired here, see §7).** [Czyzowicz2014Evacuating] also lets
the robots exchange the *absence* of the exit. A strategy in which, in the run without a
discovery, a robot reports "not there" to another (and nobody meets in the run with the
discovery) satisfies neither the old nor the new condition. The old condition, read for one
order, did express such a report (channel in `w`, the place visited is the exit of `w'`); for
both orders it did not. The repair below keeps the brief's reading; the face-to-face cone
lemma is proved under the weakest of the three readings (channel in either run, discovery in
either run), so the lower bounds would survive a later move to that reading.

## 4. The uses (audit)

Each use is classified as **U** (an upper bound: a strategy shown admissible; must be
re-proved under the new condition), **L** (a lower bound or an impossibility; must be
re-proved against the new class), or **I** (indifferent: the proof does not read the part of
the condition that changes).

Old ⇏ new in general (a witness with the channel in `w` and the discovery in `w'` for one
order, and the converse for the other order, satisfies the old condition for both orders
and the new for neither), and new ⇏ old (the defect). So both directions need checking.

### 4.1 The assemblers

| file | use | class |
|---|---|---|
| `Assemble/Search.lean` | `CommOk`, `NewsFor`, `CommOkF` (definitions); `commOkF_none`, `commOkF_of_none`; `Admissible` (field 5); `comm_ok_f2f`, `comm_ok_sr` (inclusions f2f/sr ⊆ wireless); `Admissible.crash_of_none` (none ⊆ crash); `commOkF_wireless_of_f2f`, `Admissible.wireless_of_f2f` | definitions and inclusion lemmas: re-proved |
| `Assemble/MovingTarget.lean` | `CommOk` (own definition, same defect), `Admissible` | definition: repaired the same way |
| generator `scripts/generate_models.py` | does **not** mention `CommOk`, `CommOkF`, `NewsFor` or `Learns` (grep) | nothing to regenerate |

### 4.2 Lower bounds

| file | theorem(s) | rows | what is read | class |
|---|---|---|---|---|
| `Survey/EvacuationRows/Cone.lean` | `F2FCausal`, `good_step`, `all_good`, `cone_lemma`, `agree_or_cone`, `agree_before` | base of rows 91, 92 (`evacuation-tracker.md`) | channel **and** run of the discovery | **L**: re-prove the base lemma run by run |
| `Survey/EvacuationRows/FaceToFaceLower.lean` | `triangle_runs`, `square_runs` (build `F2FCausal` from `CommOk .f2f`), `Chuangpishit2020Triangles_triangle_many_f2f_lower`, `square_two_f2f_lower_strong`, `Chuangpishit2020Triangles_square_two_f2f_lower` | rows 91 (`triangle-many-f2f`, `RNeeds √3`), 92 (`square-two-f2f`, `RNeeds 3.118`) — **PROVED** | through the cone lemma | **L** |
| `Survey/EvacuationRows/TriangleTwoLower.lean`, `TriangleLemma33.lean` | `divergence_before_visit`, `agree_through_visit_of_cone_gaps`, `lemma33_*`; `triangle_boundary_runs` | no proved row (`triangle-two-f2f` lower: STATED ONLY) | through the cone lemma | **L** (no row) |
| `Survey/EvacuationRows/Polygons.lean` | `triangle_centroid_lower`, `square_centre_lower` | rows 4, 5, 6 (wireless) | found clause only | **L**, found clause (survives: new ⇒ found clause) |
| `Survey/EvacuationRows/DiskLower.lean` | `sr_deadline_ge` (row 1 / `evacuation-disk.md` row 25, `disk-two-sr`, `RNeeds (1 + 2π/3 + √3)`), `weighted_deadline_ge` (row 2, wireless) | **PROVED** | found clause only | **L**, found clause |
| `Survey/EvacuationRows/CentroidTwoLower.lean` | `centroid_corner_lower`, `finite_discovery` | rows 22, 23 (wireless) | found clause only | **L**, found clause |
| `Survey/EvacuationRows/TwoExits.lean` | `deadline_ge` (any communication) | row 67 / `evacuation-disk.md` row 28 (`two-exits-f2f`, `RNeeds (1 + π/2)`) | found clause only | **L**, found clause |
| `Survey/EvacuationDiskWirelessLower/Assembled.lean` | `deadline_ge` | `disk-two-wireless` lower | found clause, wireless | **L**, found clause |
| `Survey/EvacuationLineNative/WirelessLower.lean` | the native wireless lower bound | `evacuation-line.md` | found clause, wireless | **L**, found clause |
| `Survey/LinearSearch/Proofs.lean` | `nine_le_T` (line, one robot, `f2f`) | `linear-search.md` lower `9` | found clause only | **L**, found clause |
| `Survey/MovingTargetSearch/Proofs.lean` | `toward_lower_attained`, `toward_lower` | `moving-target-search.md` lower `3` rows | `Met` clause only | **L**, found clause |
| `Survey/EvacuationRows/DiskSenderSpeed.lean` | `sender_divergence_needs_meeting` (an obstruction lemma, no row) | none; quoted by `proof/disk-sender-speed.md` §7 | channel in both runs | **L** (structural): false under the new condition; kept under a name that says it is about the old condition |

### 4.3 Upper bounds (admissibility)

| file | strategy | comm. | witness used | class |
|---|---|---|---|---|
| `EvacuationRows/Tour.lean` | exit-independent disk tour, every axis | all | no divergence | **I** |
| `EvacuationRows/Polygons.lean` | polygon tours | all | no divergence | **I** |
| `EvacuationRows/Repaired.lean` | tours, mimicry (line, speeds) | all | no divergence / speeds only | **I** |
| `EvacuationRows/Split.lean` | `wireless_admissible` | wireless | discovery in `w` | **U** (wireless: equivalent) |
| `EvacuationRows/Split.lean` | `faceToFace_admissible` (Equal-Travel, meeting at the centroid; rows 90, 88–89 f2f) | f2f | channel in `w`, discovery in `w` (`Or.inl`) | **U**: same-run witness, re-proof mechanical |
| `EvacuationRows/CentroidTwo.lean` | `wireless_admissible` | wireless | discovery in `w` or `w'` | **U** (wireless: equivalent) |
| `EvacuationRows/Priority.lean` | `a2_priority_admissible` (reads the wireless A2) | wireless | via `EvacuationDiskTwoWireless` | **U** (wireless) |
| `EvacuationRows/DiskLower.lean` | weighted solver (A2) | wireless | via `EvacuationDiskTwoWireless` | **U** (wireless) |
| `EvacuationRows/TwoExits.lean` | `nonvacuous` | f2f | exit-independent | **I** |
| `EvacuationRows/DiskSenderReceiver.lean` | channel lemmas `sender_to_receiver`, `receiver_to_sender_at_meeting`, `phaseR4_communication_and_schedule` | sr | channel and discovery in the same run `w` | **I** (they state `Learns … ∧ Found alg w …` in one run; no `CommOk`) |
| `EvacuationDiskSector/Assembled.lean` | `native_comm` (`disk-many-f2f`, `evacuation-disk.md` row 16, PROVED) | f2f | channel in `w`, discovery in `w` (`Or.inl`) | **U**: mechanical |
| `EvacuationDiskThreeSector/NativeCommunication.lean`, `NativeFacts.lean` | `native_commOk`, `admissible_of_communication` (`disk-three-f2f`, row 13, PROVED) | f2f | same run (`Or.inl`) | **U**: mechanical |
| `EvacuationDiskThreeWireless/Assembled.lean`, `EvacuationDiskTwoWireless/Assembled.lean` | wireless A2 / three robots | wireless | | **U** (wireless) |
| `EvacuationLineNative/Physical.lean`, `Wireless.lean`, `F2F.lean` | `native_wireless_comm`, `nativeCommOk`; the f2f doubling path (exit-independent) | wireless / f2f | discovery in `w` or `w'` (wireless); none (f2f) | **U** (wireless) / **I** |
| `LinearSearch/Proofs.lean` | the doubling, the four-way and honest-triple strategies, the speeds strategy | f2f / wireless, with crash / Byzantine | no divergence (trajectory independent of the target) | **I** |
| `MovingTargetSearch/Proofs.lean` | `lineStrategy`, `starStrategy` | f2f / sr | no divergence | **I** |
| `Patrolling`, `Chauffeuring` (generated models over `Assemble/Search.lean`) | fence strategies | f2f / sr | to be confirmed by the build | expected **I** |

### 4.4 Faults

* **Crash** (`NewsFor .crash`): the news is a discovery by a robot the adversary has not made
  faulty, in one of the two runs. The repair keeps that news and asks the channel in the same
  run: `(Learns in w ∧ j ∉ w.faulty ∧ Found in w) ∨ (Learns in w' ∧ j ∉ w'.faulty ∧ Found in w')`.
* **Byzantine** (`NewsFor .byzantine`): the news is a *difference* between the messages of
  `j` in the two runs; it is not attached to one run, and two repairs are defensible (the
  channel in either run; or the channel in a run in which `j`'s message is not silent). The
  brief allows leaving this case unchanged: **it is left unchanged** (channel in the run of
  `w`, asked for both orders). Every proved Byzantine row is an exit-independent tour
  (rows 9–12, 26, 60 of `evacuation-tracker.md`; `linear-search.md` row 9), for which the
  case is indifferent; no Byzantine lower bound is proved.

### 4.5 Expected status changes

No row is expected to be downgraded: every lower bound either reads only the found clause
(which the new condition still implies) or goes through the cone lemma, whose argument works
run by run (and is in fact simpler: a witness whose meeting and discovery are in the same run
is directly in the cone of that run's exit). Every upper bound with a face-to-face channel uses
a same-run witness. The repair stays inside `Assemble/Search.lean`, `Assemble/MovingTarget.lean`
and the call sites; it is carried through.

## 6. What was done (10 November 2026)

The repair was started by one agent (cut off by a rate limit mid-edit) and finished by a
second; the inventory below is of the final tree.

### 6.1 Per file

| file | change | class (§4) |
|---|---|---|
| `Assemble/Search.lean` | `CommOk`: channel and discovery in the **same** run, `(Learns in w ∧ Found in w) ∨ (Learns in w' ∧ Found in w')`. The former condition kept as `CommOkCrossRun` (read by no model). New: `CommOk.found`, `CommOkCrossRun.found` (the found clause), `commOk_of_sameRun`, `commOkCrossRun_of_sameRun` (a same-run witness in `w` satisfies both), `learns_wireless_iff`, `commOk_wireless_iff_crossRun` (the two conditions **agree for wireless**), `comm_ok_f2f_sr` (f2f ⊆ sr on the condition). `NewsReaches` (new): the news and the channel in the run that carries the news — none: as `CommOk`; crash: `Learns in w ∧ j ∉ w.faulty ∧ Found in w`, or the same in `w'`; Byzantine: **unchanged** (channel in `w`, message difference). `CommOkF` now reads `NewsReaches`; `NewsReaches.news` recovers `NewsFor`. Re-proved: `commOkF_none`, `commOkF_of_none`, `comm_ok_f2f`, `comm_ok_sr`, `Admissible.crash_of_none`, `commOkF_wireless_of_f2f`, `ofDisk_admissible`. | definitions, inclusions |
| `Assemble/MovingTarget.lean` | `CommOk`: same repair with `Met`; new `CommOk.met`. | definition |
| `Survey/EvacuationRows/Cone.lean` | `F2FCausal` is now the **weakest** reading (meeting in either run, discovery in either run); `F2FCausalSameRun` (the generated condition now) and `F2FCausalCrossRun` (the former) both imply it (`F2FCausal.of_sameRun`, `.of_crossRun`). The step of the induction is factored as `step_bound` (any meeting run `ρ`, any discovery run `σ`); `good_step` re-proved through it. `cone_lemma`, `all_good`, `agree_or_cone`, `agree_before`: **names and statements unchanged**, hypothesis `F2FCausal` now weaker, so the lemmas are stronger. | L, re-proved |
| `Survey/EvacuationRows/FaceToFaceLower.lean` | `triangle_runs`, `square_runs` build `VertexRuns.causal` through `F2FCausal.of_sameRun`. `VertexRuns` fields unchanged. | L (rows 91, 92) |
| `Survey/EvacuationRows/TriangleTwoLower.lean` | `triangle_boundary_runs`: same one-line change. `divergence_before_visit`, `two_unvisited_lower` and the other lemmas: **unchanged**. | L (no row) |
| `Survey/EvacuationRows/DiskSenderSpeed.lean` | The old obstruction kept as `sender_divergence_needs_meeting_crossRun` (about `CommOkCrossRun`). `sender_divergence_needs_meeting` **now states the new condition** (meeting in one of the two runs, the run of the discovery). New `sender_witness_of_meeting_in_run`: a meeting in the run of the discovery alone is a witness for both orders of the pair (the receiver of [Georgiou2022Asymmetric] Algorithm 1). Section comment rewritten: the obstruction is gone, the strategy is what is missing. | L (structural) |
| `Survey/EvacuationRows/{Polygons,DiskLower,CentroidTwoLower,TwoExits}.lean`, `EvacuationDiskWirelessLower/Assembled.lean`, `EvacuationLineNative/WirelessLower.lean`, `LinearSearch/Proofs.lean` (`nine_le_T`) | destructuring of the old witness replaced by `CommOk.found` | L, found clause |
| `MovingTargetSearch/Proofs.lean` (`toward_lower_attained`) | `CommOk.met` | L, met clause |
| `Survey/EvacuationRows/Split.lean` | `wireless_admissible`, `faceToFace_admissible`: witnesses re-packed (`Or.inl ⟨Learns, Found⟩` / `Or.inr …`) | U, same-run |
| `Survey/EvacuationRows/CentroidTwo.lean` | `wireless_admissible`: same | U (wireless) |
| `EvacuationDiskSector/Assembled.lean` (`native_comm`) | `Or.inl ⟨meeting, hfound⟩` | U, same-run (row 16) |
| `EvacuationDiskThreeSector/NativeCommunication.lean` (`native_commOk`) | same | U, same-run (row 13) |
| `EvacuationDiskThreeWireless/Assembled.lean` (`native_commOk`) | `Or.inl ⟨ht1, …⟩` / `Or.inr ⟨ht1, …⟩` | U (wireless) |
| `EvacuationLineNative/Physical.lean` (`native_wireless_comm`) | same | U (wireless) |

Untouched and building unchanged: `NativeFacts.lean`, `EvacuationDiskThreeSector/Assembled.lean`,
`EvacuationLineNative/Wireless.lean`, `EvacuationDiskTwoWireless/Assembled.lean`,
`EvacuationRows/{Priority,Tour,Repaired,DiskSenderReceiver,TriangleLemma33}.lean`, the
generated Patrolling and Chauffeuring models (class **I**, as expected), `LinearSearch`'s
upper bounds (exit-independent, **I**). The generator `scripts/generate_models.py` does not
mention the condition: nothing regenerated.

### 6.2 Rows

* **Lower bounds re-proved against the new (weaker) condition**, all still **PROVED**:
  `evacuation-tracker.md` rows 91 (`triangle-many-f2f`, `RNeeds √3`) and 92
  (`square-two-f2f`, `RNeeds 3.118`) through the cone lemma; rows 1 / `evacuation-disk.md`
  row 25 (`disk-two-sr`, `RNeeds (1 + 2π/3 + √3)`), 2, 4–6, 22, 23, 67 / disk row 28, the
  `disk-two-wireless` lower bound, the native line wireless lower bound, `linear-search.md`
  row 2 (`RNeeds 9`) and the `moving-target-search.md` lower bounds `3` through the found
  (met) clause.
* **Upper bounds re-proved admissible**, all still **PROVED**: rows 88–90 (Split, wireless
  and f2f), `disk-many-f2f` (disk row 16), `disk-three-f2f` (row 13), `disk-three-wireless`,
  the line wireless rows, the centroid wireless rows; the exit-independent tours, the linear
  search and moving-target strategies, and the Patrolling / Chauffeuring fence strategies
  needed no change.
* **Status changes: none.** No tracker row was edited. `evacuation-disk.md` row 24
  (`disk-two-sr` upper, `π + 2`) stays **STATED ONLY**; its blocker is now only the strategy
  (the full trajectories and the sender phase), not the condition.

### 6.3 Shared statements

* `F2FCausal` (Cone.lean) changed meaning: it is now weaker (meeting in either run). Every
  lemma that takes it as a hypothesis (`cone_lemma`, `all_good`, `agree_or_cone`,
  `agree_before`, and through `VertexRuns.causal` all of `TriangleTwoLower.lean`) keeps its
  name and text and becomes stronger. A consumer that **destructs** `V.causal` now receives
  `FaceToFace γa … ∨ FaceToFace γb …` for the meeting; a consumer that **builds** a
  `VertexRuns` has less to prove. The other agent's untracked `TriangleTools.lean` and
  `TriangleSymmetry.lean` are already written against the new shape and build;
  `TriangleLemma32.lean` (untracked, not touched) fails at lines 170 and 182 with
  "No goals to be solved" after `rw [dist_comm]` — a defect of that file in progress,
  unrelated to the condition.
* `sender_divergence_needs_meeting` (DiskSenderSpeed.lean) **changed statement** (now about
  the new condition; the old statement is `sender_divergence_needs_meeting_crossRun`). No
  Lean file used it.

### 6.4 Checks

* `LEAN_NUM_THREADS=3 lake build`: first run 4 failures (`EvacuationDiskSector/Assembled`,
  `EvacuationLineNative/Physical`, `EvacuationDiskThreeSector/NativeCommunication`,
  `EvacuationDiskThreeWireless/Assembled`: witnesses in the old shape), fixed; second run
  **Build completed successfully (9779 jobs)** (`scratch/build-commok-nov10-b.log`).
* `lake env lean scripts/audit_axioms.lean`: **checked 44398 theorems; non-standard axioms:
  0** (`scratch/audit-commok-nov10.log`).
* `git diff` of `MobilityMatters/` adds no `sorry`, `admit`, `native_decide` or `axiom`.
* The site was not rebuilt.

## 7. What is left

1. **The report of absence** (§3). [Czyzowicz2014Evacuating] lets the robots exchange the
   absence of the exit too. A strategy in which, in the run without the discovery, a robot
   tells another "not there", and the robots of the run with the discovery never meet,
   satisfies neither the old nor the new condition, so such strategies are still excluded.
   No proved upper bound needs one. Before the condition is widened, the lower bounds
   should be checked against the weaker class. The face-to-face cone lemma already holds
   under `F2FCausal` (meeting in either run, discovery in either run), so rows 91–92 would
   survive. The found-clause lower bounds read only "some robot found the exit of one of the
   runs", which a report of absence does not give, so they would need a new argument.
2. **The Byzantine case** of `NewsReaches` is unchanged (§4.4). No Byzantine lower bound is
   proved, so nothing depends on the choice yet.
3. **`proof/disk-sender-speed.md`** (another report, not edited here) still describes
   `sender_divergence_needs_meeting` as the obstruction that blocks the row (its lines 206,
   234 and §7, line 269). The lemma of that name now states the new condition, and the
   obstruction is `sender_divergence_needs_meeting_crossRun`, which no model reads. That
   report and the `evacuation-disk.md` row 24 note ("Missing … `CommOk` proof") should say
   that what is missing is only the strategy (§6.2).
4. `TriangleLemma32.lean` of the other agent: see §6.3.
