module

public import MobilityMatters.Techniques.LinearDispersion.SyncLinearCover

@[expose] public section

/-!
# The staged rule of `SyncLinearDesign`: one slot of phase G, mode EXPAND (hub task 7717)

The growth phase (phase G) of the rule `slRule`, **our own completion of [Kshemkalyani2025Almost] §8.1
p. 21 (Theorem 8.1; merging idea p. 20), never the printed algorithm**.  In EXPAND a leader walks around its
tree; at each new entry its unsettled robots probe the ports of the node, and an empty neighbour is claimed.
This file

* shows that the first version of `ExpandInv` was **not inductive**, and proves with the changed one
* the slot step of EXPAND in all slots that change no record and no site: a new node, an old node, the
  way back of the probers, own nodes only, and the return from a claim that succeeded (with the quota);
* the joint step of all trees, all modes, for the slots in which no leader claims or meets a foreign node.

## Status

| source | Lean name | hypotheses | status |
|---|---|---|---|
| the old `ExpandInv` allows a snapshot whose next slot breaks `LeadInv` | `gap_old`, `gap_breaks` | none (one snapshot, 2 nodes with a self-loop, `N = 2`; **not a run**) | PROVED (counterexample) |
| the new `ExpandInv` is the old one and `scan ≤ 1` while the robots work | `expandInv_iff` | none | PROVED |
| the tour ends only if all nodes are own nodes, which needs `t = s` | `not_closed` | connected graph; `k ≤ n`; `TreeInv` with no pending claim and no event `meet`; fewer sites than robots | PROVED |
| new node: read the record, begin to probe | `fresh_next` | `SlotRun`; `TreeOk`; `Exp`; `Free`; `probe = scan = 0`; `added < quota`; `t < s < 2N`; first visit; positive degree | PROVED |
| old node: one step of the tour | `later_next` | the same with a later visit, `nx` as in `AtVisit`, the node closed; connected graph, `k ≤ n` | PROVED |
| the probers return | `back_next` | `SlotRun`; `TreeAt`; `Exp`; `ProbeInv`; `probe = 2`; `claim = ok = 0`; `scan ≤ 1`; numbers as above; first visit; `off < degree`; closed up to `off`; **`Guests` and `Hosts`: what the other trees show in round 4** | PROVED (CONDITIONAL: `Guests`, `Hosts`; both proved in `guests_hosts` from `Mid4` of the other trees) |
| own nodes only: next ports, or the next step of the tour | `own_next` | `SlotRun`; `TreeOk`; `Exp`; `Free`; `ProbeInv`; `probe = 3`; `scan ≤ 1`; numbers as above; first visit; closed up to `off`; connected graph, `k ≤ n`; every probe has `res = 2` | PROVED |
| after a won claim: all settled, large tree, **quota**, or next ports | `won_next` | `SlotRun`; `TreeOk`; `Exp` for `wonReg`; `carry`; `probe = 0`; `claim = 4`; `ok ≠ 0`; `scan ≤ 1`; `t < s`; first visit; `clp` is the first child; `off < degree`; closed up to `off` | PROVED |
| these five for one tree | `expand_next` | `SlotRun`; `TreeAt`; `carry`; `answer`; connected graph, `k ≤ n`; `LeadInv`; `PlainExpand`; `Guests` and `Hosts` if `probe = 2` | PROVED (CONDITIONAL: `Guests`, `Hosts`) |
| what a tree shows in round 4 | `calm_mid4`, `start_mid4`, `away_mid4`, `cover_mid4` | `SlotRun` and: no leader (`CalmOk`); `TreeOk`, `carry`, `Start`; `TreeAt`, probers away; `TreeOk`, `CoReady`, `LeadCov` | PROVED |
| one tree among the others | `plain_next` | `SlotRun`; `GrowInv` at `j`; `WaitOk`; `PhaseReg` at the end of phase U; different identifiers; connected graph, `k ≤ n`; the robot leads; `PlainExpand`; if `probe = 2`, every other leader is `Light`, `Covers` or `PlainExpand` | PROVED |
| the joint step, all modes | `growInv_plain` | the same without the last three, and every leader is `Light`, `Covers` or `PlainExpand` | PROVED (CONDITIONAL: no leader claims or meets a foreign node in this slot) |
| the same in a run: part of the induction step of `GrowInvOk` | `growInv_plain_run` | `Sync R`; `Unified`; `j + 1 < growSlots s`; `GrowInv` and `WaitOk` at `j`; the same about the leaders | PROVED (CONDITIONAL: as `growInv_plain`) |
| EXPAND: a claimed node, a foreign node | proved in `SyncLinearClaim` | | PROVED there (claimed and foreign slots of EXPAND) |
| `GrowInvOk`, `ExpandOk` | `SyncLinearClaim.growInvOk`; `SyncLinearSettle.expandOk` | | both PROVED there (the latter from `SyncLinearSettle.expandBy`) |

No survey row follows from this file.

## The gap in the first version

While the robots probe or claim, `ExpandInv` did not restrict the register `scan` of the leader.  With
`probe = 3` and `scan = 2` the leader takes its own settled robot for a foreign one and gives the event
`meet` with no door in its tree (`gap_breaks`).  The rule itself never reaches this: `scan` is 0 or 1 when
the robots begin to work.  `ExpandInv` in `SyncLinearPhases` now says `scan ≤ 1` there.

**Test of the clauses (a computation, not a proof).**  `core` of this library was run on random connected
graphs, some with self-loops, 3 to 10 nodes, 1 to 3 groups, stages `N = 1, …, 8`.  In 160 runs (16608 pairs of a
leader and a slot boundary, 1673 with `probe = 3`) none of these clauses failed: `carry`, `answer`, `scan = 0`
at rest, `scan ≤ 1` at work.  Eight planted faults, 5 runs each, were each caught by the clause for which they
were planted, in 1 to 5 of the 5 runs.  A fifth clause (no half-done `probe` or `claim` at a boundary) did
not fail either, but had no planted fault.  In 120 of the runs, 10857 of 12106 slots with a leader, and 3712
of 5029 pairs of a slot and a leader in EXPAND, were of the kinds proved here (counted by a
hand-written program that decides these kinds; it is not verified).

## What is not covered

* **A claimed node (proved in `SyncLinearClaim`, not here).**  Three slots: the leader sees an empty neighbour (`probe = 3`, `res ≤ 1`), writes the
  port into the record of its node and leaves; it is at the new node (`claim = 3`), where trees may compete;
  and the tree has the new leaf.  These slots need `SyncLinearCover.TreeStep`, not `TreeNext`.
* **A foreign node (proved in `SyncLinearClaim`, not here).**  The leader sees one (`probe = 3`, `res = 3`), or its claim was refused (`claim = 4`,
  `ok = 0`): the record gets a door, the event is `meet`, and `MeetAt` has to be proved.
* A slot in which the probers of one tree are away while another tree is in one of these cases: a neighbour
  may then become a node of the other tree between rounds 0 and 4, and then `Guests` is false.
* `ExpandOk`, with the number of slots of an EXPAND tour: PROVED in `SyncLinearSettle` (`expandOk`, from `expandBy`).  (`GrowInv` at `j = 0` is proved in
  `SyncLinearTours`; `GrowInvOk` is proved in `SyncLinearClaim`, using the claimed and foreign slots
  proved there.)

## The argument

* `reach7`: the leader reads the record of its node in round 0 or 4 and then waits, so each slot is given by
  one register before the reading and one after it.
* The probers look in rounds 0 and 4 (`Seen`); a node with two homes is seen from one of the two
  (`back_next`).  For this the other trees must be in place in round 4: `Mid4`.
* The ports are shared by the rank of the identifiers (`rank_unique`, `batch_next`).
* If the tour ended in EXPAND, every node of the tree would have only own neighbours; the graph is connected,
  so the tree has `n ≥ k` nodes, but it has fewer nodes than robots (`not_closed`).

Import closure: 41 files (that of `SyncLinearCover`, 40, and this file).

Moved from `Survey/Dispersion/SyncLinearExpand.lean` (hub task 445), names and namespace unchanged: dispersion and
leader election both use it.
-/

set_option linter.unusedSimpArgs false
namespace MobilityMatters.Survey.Dispersion.SyncLinearExpand
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.SyncLinearDesign
open MobilityMatters.Survey.Dispersion.SyncLinearPhases
open MobilityMatters.Survey.Dispersion.SyncLinearGrow

variable {n D k : ℕ}

section
/-! ## The missing clause: `scan` while the robots probe -/

/-- Every snapshot has a next one. -/
theorem round_exists (S : Snap n D k) : ∃ S', Round S S' := by
  let co := fun i : Fin k => (Finset.univ.filter fun j => j ≠ i ∧ S.pos j = S.pos i).toList.map S.reg
  exact ⟨⟨S.G, fun i => goTo S (S.pos i) (outOf S i (co i)).2,
    fun i => { (outOf S i (co i)).1 with id := (S.reg i).id }⟩, rfl,
    fun i => ⟨co i, List.Perm.refl _, rfl, rfl⟩⟩

/-- A slot can begin with every snapshot whose registers and clock fit. -/
theorem slotRun_exists (S : Snap n D k) {N T₀ : ℕ} (hg : ∀ i, Good N T₀ (S.reg i))
    (h1 : T₀ % 8 = 0) (h2 : G0 N ≤ T₀) (h3 : T₀ + 8 < L0 N) :
    ∃ sn : ℕ → Snap n D k, sn 0 = S ∧ SlotRun sn N T₀ := by
  choose f hf using fun S : Snap n D k => round_exists S
  exact ⟨fun r => f^[r] S, rfl, fun r _ => by
    rw [Function.iterate_succ_apply']; exact hf _, hg, h1, h2, h3⟩

/-- `ExpandInv` as it was before this file: `scan` is not restricted while the robots probe or claim. -/
def ExpandInvOld (S : Snap n D k) (ld : Fin k) (b : Fin n) (w : Site k) (τ : Kids (Site k)) : Prop :=
  let L := S.reg ld
  let l := L.lab
  let deg := S.G.degree b
  L.ev = .no ∧ covered τ = (L.t - L.added) / 2 ∧ L.quota = (L.t - L.added + 3) / 4 ∧
  L.added < L.quota ∧
  (∃ pre v post, τ.tour = pre ++ v :: post ∧ v.site = w ∧ AtVisit S L v ∧
    (∀ z ∈ pre, z.came = none → ∃ x, sitePos S z.site = some x ∧ ClosedTo S l x (S.G.degree x)) ∧
    (v.came ≠ none → L.probe = 0 ∧ L.claim = 0 ∧ ClosedTo S l b deg)) ∧
  ((L.probe = 0 ∧ L.claim = 0 ∧ L.scan = 0 ∧ Resting S ld b) ∨
    (L.off < deg ∧ ClosedTo S l b L.off ∧
      ((L.claim = 0 ∧ ProbeInv S ld b w) ∨
        (L.probe = 0 ∧ ∃ p u, L.clp = some p ∧ (siteRec S w).kid = some p ∧
          L.retp = some (revN (S.G.rev b) p) ∧ S.hop b p = some u ∧
          (ClaimAway S ld b u ∨ ClaimBack S ld b u)))))

/-- The new clause is the only change. -/
theorem expandInv_iff (S : Snap n D k) (ld : Fin k) (b : Fin n) (w : Site k) (τ : Kids (Site k)) :
    ExpandInv S ld b w τ ↔ ExpandInvOld S ld b w τ ∧
      ((S.reg ld).probe ≠ 0 ∨ (S.reg ld).claim ≠ 0 → (S.reg ld).scan ≤ 1) := by
  unfold ExpandInv ExpandInvOld
  dsimp only
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6 | ⟨h6, h7, h8⟩⟩
    · exact ⟨⟨h1, h2, h3, h4, h5, Or.inl h6⟩, fun _ => by rw [h6.2.2.1]; exact Nat.zero_le _⟩
    · exact ⟨⟨h1, h2, h3, h4, h5, Or.inr ⟨h6, h8⟩⟩, fun _ => h7⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6 | ⟨h6, h8⟩⟩, h7⟩
    · exact ⟨h1, h2, h3, h4, h5, Or.inl h6⟩
    · refine ⟨h1, h2, h3, h4, h5, Or.inr ⟨h6, h7 ?_, h8⟩⟩
      rcases h8.2 with ⟨-, h9, -⟩ | ⟨-, p, u, -, -, -, -, h9 | h9⟩
      · left; rcases h9 with h9 | h9 <;> omega
      · right; have := h9.1; omega
      · right; have := h9.1; omega

/-- Two nodes; port 0 of node 0 is a self-loop, port 1 leads to node 1. -/
def gapGraph : PortGraph (Fin 2) 2 where
  degree := ![2, 1]
  degree_le := by decide
  nbr := ![![0, 1], ![0, 0]]
  nbr_inj := by decide
  rev := ![![0, 0], ![1, 0]]
  rev_valid := by decide
  rev_spec := by decide

/-- The settled robot of `gapSnap`, at clock `T`. -/
def gapStl (T : ℕ) : Reg := stlReg 0 0 2 T { root := true }

/-- The leader of `gapSnap`: it is back from port 0, which leads to its own node, and `scan = 2`. -/
def gapLead (T : ℕ) : Reg :=
  { leadReg 1 0 2 T 2 1 .no with
    mode := .expand, carry := true, down := true, probe := 3, res := 2, resp := some 0,
    retp := some 0, quota := 1, scan := 2 }

/-- The leader one round later: event `meet`. -/
def gapMeet (T : ℕ) : Reg :=
  { gapLead T with ev := .meet, scan := 0, mode := .uncover, probe := 1, off := 1, got := true }

/-- **The snapshot of the gap**: one settled robot and its leader on node 0, `N = 2`. -/
def gapSnap : Snap 2 2 2 := ⟨gapGraph, fun _ => 0, ![gapStl 328, gapLead 328]⟩

theorem gap_good (i : Fin 2) : Good 2 328 (gapSnap.reg i) := by
  match i with
  | 0 => exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩)
  | 1 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))

theorem gap_site (x : Site 2) : OwnSite gapSnap 0 x ↔ x = (0, false) := by
  revert x
  unfold OwnSite IsSite Snap.role
  decide

/-- The old invariant of the leader holds in `gapSnap`: every clause of `LeadInv`, with `ExpandInvOld`. -/
theorem gap_old : OwnSite gapSnap 0 (0, false) ∧ sitePos gapSnap (0, false) = some 0 ∧
    TreeInv gapSnap 0 none ((gapSnap.reg 1).ev = .meet) (0, false) (.node (0, false) .nil .nil) ∧
    crew gapSnap 0 = 2 ∧ EventOk 2 (gapSnap.reg 1) ∧
    ExpandInvOld gapSnap 1 0 (0, false) (.node (0, false) .nil .nil) := by
  have hs : OwnSite gapSnap 0 (0, false) := (gap_site _).2 rfl
  have hown : Own gapSnap 0 0 := ⟨_, hs, rfl⟩
  have hm : ∀ i, ¬ Mate gapSnap 1 i := by unfold Mate; decide
  refine ⟨hs, rfl, ⟨⟨.nil, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun x hx _ => (gap_site x).1 hx, fun x => ?_,
    by simp [Kids.sites], fun x hx => ?_, fun h => ?_, fun _ x hx => ?_⟩, ?_, ?_, rfl, rfl, rfl, by decide,
    ⟨[], ⟨(0, false), 0, none⟩, [], rfl, rfl, ⟨rfl, rfl, fun h => absurd rfl h⟩,
      fun z hz => (List.not_mem_nil hz).elim, fun h => absurd rfl h⟩, Or.inr ⟨by decide, fun p hp => (Nat.not_lt_zero p hp).elim,
      Or.inl ⟨rfl, Or.inr rfl, rfl, fun i hi => (hm i hi).elim, fun p _ _ h3 => ?_, fun i hi => ?_⟩⟩⟩
  · rw [gap_site]; simp [Kids.sites]
  · rw [(gap_site x).1 hx]; exact ⟨rfl, rfl, rfl⟩
  · exact absurd h (by decide)
  · rw [(gap_site x).1 hx]; rfl
  · unfold crew; rw [Finset.filter_true_of_mem (by unfold Snap.role; decide)]; rfl
  · exact ⟨by decide, by decide⟩
  · have h4 : (Finset.univ.filter fun i => mate (gapSnap.reg 1) (gapSnap.reg i) = true) = ∅ := by decide
    have h5 : p ≤ 0 + (Finset.univ.filter fun i => mate (gapSnap.reg 1) (gapSnap.reg i) = true).card := h3
    rw [h4] at h5
    obtain rfl : p = 0 := by simpa using h5
    exact ⟨1, ⟨Or.inl rfl, rfl⟩, fun i hi => hi.1.resolve_right (hm i)⟩
  · obtain rfl := hi.resolve_right (hm i)
    exact Or.inr ⟨0, 0, rfl, le_rfl, by decide, rfl, rfl, rfl, fun h => absurd h (by decide),
      fun _ => ⟨rfl, Or.inl ⟨rfl, hown⟩⟩⟩

theorem gap_co {S : Snap 2 2 2} (hp : ∀ i, S.pos i = 0) {i j : Fin 2} (hij : j ≠ i) {co : List Reg}
    (h : CoOf S i co) : co = [S.reg j] := by
  have h1 : (Finset.univ.filter fun j => j ≠ i ∧ S.pos j = S.pos i) = {j} := by
    ext x; simp only [hp, and_true, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    omega
  unfold CoOf at h
  rw [h1] at h
  simpa using h

/-- The rounds 0 to 6 of a slot that begins with `gapSnap`. -/
theorem gap_rounds {sn : ℕ → Snap 2 2 2} (h0 : sn 0 = gapSnap) (hsn : SlotRun sn 2 328) :
    ∀ r < 7, (∀ i, (sn (r + 1)).pos i = 0) ∧ (sn (r + 1)).reg 0 = gapStl (328 + (r + 1)) ∧
      (sn (r + 1)).reg 1 = gapMeet (328 + (r + 1)) := by
  have key : ∀ r < 7, ∀ L : Reg, (∀ i, (sn r).pos i = 0) → (sn r).reg 0 = gapStl (328 + r) →
      (sn r).reg 1 = L →
      (∀ rv, core 2 rv (gapStl (328 + r)) [L] = (gapStl (328 + (r + 1)), none)) →
      (∀ rv, core 2 rv L [gapStl (328 + r)] = (gapMeet (328 + (r + 1)), none)) → L.id = 1 →
      (∀ i, (sn (r + 1)).pos i = 0) ∧ (sn (r + 1)).reg 0 = gapStl (328 + (r + 1)) ∧
      (sn (r + 1)).reg 1 = gapMeet (328 + (r + 1)) := by
    intro r hr L h1 h2 h3 h4 h5 h6
    have hG : (sn r).G.degree 0 = 2 := by rw [hsn.graph r (by omega), h0]; rfl
    obtain ⟨c0, a1, a2, a3⟩ := (hsn.round r (by omega)).step 0
    obtain ⟨c1, b1, b2, b3⟩ := (hsn.round r (by omega)).step 1
    unfold outOf at a2 a3 b2 b3
    rw [gap_co h1 (j := 1) (by decide) a1, h1, hG, h2, h3, h4] at a2 a3
    rw [gap_co h1 (j := 0) (by decide) b1, h1, hG, h2, h3, h5] at b2 b3
    refine ⟨fun i => ?_, a2, ?_⟩
    · match i with
      | 0 => exact a3
      | 1 => exact b3
    · rw [b2, h6]; rfl
  intro r
  induction r with
  | zero =>
    intro _
    refine key 0 (by omega) (gapLead 328) ?_ ?_ ?_ (fun rv => by rfl) (fun rv => by rfl) rfl <;> rw [h0]
    · exact fun _ => rfl
    · rfl
    · rfl
  | succ r ih =>
    intro hr
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    refine key (r + 1) hr _ h1 h2 h3 ?_ ?_ rfl
    all_goals
      intro rv
      obtain h | h | h | h | h | h : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
      all_goals subst h; rfl

/-- **The old `ExpandInv` is not inductive.**  `gapSnap` satisfies it (`gap_old`); a slot can begin with
`gapSnap`, and after every such slot the leader has the event `meet` and still probes, no settled robot
has a door, and `LeadInv` fails. -/
theorem gap_breaks : (∃ sn, sn 0 = gapSnap ∧ SlotRun sn 2 328) ∧
    ∀ sn, sn 0 = gapSnap → SlotRun sn 2 328 →
      ((sn 8).reg 1).ev = .meet ∧ ((sn 8).reg 1).probe = 2 ∧
      (∀ i, (sn 8).role i = .stl → ((sn 8).reg i).rec0.door = none ∧ ((sn 8).reg i).two = false) ∧
      ∀ j, ¬ LeadInv (sn 8) 2 j 1 := by
  refine ⟨slotRun_exists _ gap_good rfl (by decide) (by decide), fun sn h0 hsn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := gap_rounds h0 hsn 6 (by omega)
  have hG : (sn 7).G.degree 0 = 2 := by rw [hsn.graph 7 (by omega), h0]; rfl
  obtain ⟨c0, a1, a2, -⟩ := (hsn.round 7 (by omega)).step 0
  obtain ⟨c1, b1, b2, -⟩ := (hsn.round 7 (by omega)).step 1
  unfold outOf at a2 b2
  rw [gap_co h1 (j := 1) (by decide) a1, h1, hG, h2, h3] at a2
  rw [gap_co h1 (j := 0) (by decide) b1, h1, hG, h2, h3] at b2
  have e1 : ((sn 8).reg 1).ev = .meet := by rw [b2]; rfl
  have e2 : ((sn 8).reg 1).probe = 2 := by rw [b2]; rfl
  have e3 : ((sn 8).reg 1).mode = .uncover := by rw [b2]; rfl
  refine ⟨e1, e2, fun i hi => ?_, fun j h => ?_⟩
  · match i with
    | 0 => rw [a2]; exact ⟨rfl, rfl⟩
    | 1 => exact absurd (by unfold Snap.role; rw [b2]; rfl : (sn 8).role 1 = .lead) (by rw [hi]; decide)
  · have := (leadInv_zero h (Or.inr (Or.inl e3))).1
    omega

end

section
/-! ## The register of the leader in EXPAND -/

/-- One step of the EXPAND tour: to the child behind `q`, or up; at the root the leader stays. -/
def tourRes (a : Reg) (q : Option ℕ) (R : NodeRec) : Reg :=
  match q with
  | some p => goDown a p
  | none => if a.dep == 0 then a else goUp a R

section
variable {deg : ℕ} {rv : ℕ → ℕ} {Y : Reg} {co : List Reg} {r N T : ℕ} {h : Reg}

/-- EXPAND after the decision about the last batch. -/
def expTail (a : Reg) (co : List Reg) (r : ℕ) : Reg :=
  if a.scan == 1 then a
  else if a.scan == 0 && a.probe == 1 then a
  else
    match rd a co r with
    | none => a
    | some h =>
      if a.scan == 2 then event { a with got := true } .meet
      else if a.scan == 3 then tourRes { a with got := true, scan := 0 } a.vf (recHere h)
      else if a.down then { a with got := true, off := 0, vf := (recHere h).kid, probe := 1 }
      else tourRes { a with got := true } a.nx (recHere h)

theorem expandStep_eq : expandStep deg rv Y co r = if Y.probe == 3 && r != 0 then Y else
    expTail (if Y.probe == 3 then expandDecide deg rv Y co else Y) co r := rfl

theorem expand_none (h1 : Y.probe = 0) (h2 : rd Y co r = none) : expandStep deg rv Y co r = Y := by
  unfold expandStep; simp [h1, h2]

theorem expand_busy (h1 : Y.probe = 1) (h2 : Y.scan ≤ 1) : expandStep deg rv Y co r = Y := by
  unfold expandStep
  obtain h3 | h3 : Y.scan = 0 ∨ Y.scan = 1 := by omega
  all_goals simp [h1, h3]

theorem expand_new (h1 : Y.probe = 0) (h2 : Y.scan = 0) (h3 : Y.down = true)
    (h4 : rd Y co r = some h) : expandStep deg rv Y co r =
      { Y with got := true, off := 0, vf := (recHere h).kid, probe := 1 } := by
  unfold expandStep; simp [h1, h2, h3, h4]

theorem expand_tour (h1 : Y.probe = 0) (h2 : Y.scan = 0) (h3 : Y.down = false)
    (h4 : rd Y co r = some h) :
    expandStep deg rv Y co r = tourRes { Y with got := true } Y.nx (recHere h) := by
  rw [expandStep_eq, ite_eq_right (by simp [h1]), ite_eq_right (by simp [h1])]
  unfold expTail; rw [h4]
  rw [ite_eq_right (by simp [h2]), ite_eq_right (by simp [h1])]
  dsimp only
  rw [ite_eq_right (by simp [h2]), ite_eq_right (by simp [h2]), ite_eq_right (by simp [h3])]

theorem expand_scan3 (h1 : Y.probe = 0) (h2 : Y.scan = 3) (h4 : rd Y co r = some h) :
    expandStep deg rv Y co r = tourRes { Y with got := true, scan := 0 } Y.vf (recHere h) := by
  rw [expandStep_eq, ite_eq_right (by simp [h1]), ite_eq_right (by simp [h1])]
  unfold expTail; rw [h4]; simp [h2]

/-- All probers that left have seen the own tree. -/
def OwnBatch (Y : Reg) (co : List Reg) : Prop :=
  ∀ b, b = Y ∨ (b ∈ co ∧ b.role = .free ∧ b.lab = Y.lab) → b.resp ≠ none → b.res = 2

theorem decide_own (h : OwnBatch Y co) : expandDecide deg rv Y co =
    if Y.off + nfree Y co + 1 < deg then { Y with probe := 1, off := Y.off + nfree Y co + 1 }
      else { Y with probe := 0, off := Y.off + nfree Y co + 1, scan := 3 } := by
  have key : ∀ p : Reg → Bool, (∀ b, p b = true → b.res ≠ 2) →
      ((Y :: co.filter fun b => b.role == .free && b.lab == Y.lab).filter p).filterMap (·.resp) = [] := by
    intro p hp
    rw [List.filterMap_eq_nil_iff]
    intro b hb
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hb
    by_contra h3
    refine hp b h2 (h b ?_ h3)
    rcases List.mem_cons.1 h1 with h1 | h1
    · exact Or.inl h1
    · obtain ⟨h4, h5⟩ := List.mem_filter.1 h1
      simp only [Bool.and_eq_true, beq_iff_eq] at h5
      exact Or.inr ⟨h4, h5⟩
  unfold expandDecide
  dsimp only
  rw [key _ (fun b hb => by simp only [Bool.and_eq_true, beq_iff_eq] at hb; omega),
    key _ (fun b hb => by simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb; omega)]
  rfl

theorem expand_more (h1 : Y.probe = 3) (h2 : Y.scan ≤ 1) (h3 : OwnBatch Y co)
    (h4 : Y.off + nfree Y co + 1 < deg) :
    expandStep deg rv Y co 0 = { Y with probe := 1, off := Y.off + nfree Y co + 1 } := by
  rw [expandStep_eq, ite_eq_right (by simp), ite_eq_left (by simp [h1]), decide_own h3, ite_eq_left h4]
  unfold expTail
  obtain h5 | h5 : Y.scan = 0 ∨ Y.scan = 1 := by omega
  all_goals simp [h5]

theorem expand_end (h1 : Y.probe = 3) (h3 : OwnBatch Y co) (h4 : ¬ Y.off + nfree Y co + 1 < deg) :
    expandStep deg rv Y co 0 =
      expandStep deg rv { Y with probe := 0, off := Y.off + nfree Y co + 1, scan := 3 } co 0 := by
  rw [expandStep_eq, ite_eq_right (by simp), ite_eq_left (by simp [h1]), decide_own h3, ite_eq_right h4,
    expandStep_eq, ite_eq_right (by simp), ite_eq_right (by simp)]

theorem leader_start (hN : Y.N = N) (hT : Y.T = T) (h1 : T < L0 N) (h2 : Y.mode ≠ .idle) :
    leadStart Y = Y := leadStart_eq hN hT h1 fun g => absurd g h2

theorem leader_expand (hN : Y.N = N) (hT : Y.T = T) (h1 : T < L0 N) (hm : Y.mode = .expand)
    (hr : r < 7) (hp : Y.probe ≠ 2) (hc : Y.claim = 0) :
    leader deg rv Y co r = (expandStep deg rv Y co r, none) := by
  unfold leader
  rw [ite_eq_right (by simp [hp]), ite_eq_right (by simp; omega)]
  dsimp only
  rw [leader_start hN hT h1 (by rw [hm]; decide), ite_eq_right (by simp [hc]), ite_eq_right (by simp [hc]), hm]

theorem leader_claim4 (hN : Y.N = N) (hT : Y.T = T) (h1 : T < L0 N) (hm : Y.mode = .expand)
    (hr : r < 7) (hp : Y.probe = 0) (hc : Y.claim = 4) : leader deg rv Y co r =
      ((match rd Y co r with
        | none => Y
        | some _ => claimBack { Y with got := true }), none) := by
  unfold leader
  rw [ite_eq_right (by simp [hp]), ite_eq_right (by simp; omega)]
  dsimp only
  rw [leader_start hN hT h1 (by rw [hm]; decide), ite_eq_right (by simp [hc]), ite_eq_left (by simp [hc])]
  cases rd Y co r <;> rfl

/-- A leader that has done its work of this slot, or waits for a record. -/
structure Calm (Y : Reg) : Prop where
  probe : Y.probe ≤ 1
  busy : Y.probe = 1 → Y.mode = .expand ∧ Y.claim = 0 ∧ Y.scan ≤ 1
  claim : Y.claim = 0 ∨ Y.claim = 4
  mode : Y.mode = .expand ∨ Y.mode = .ret ∨ Y.mode = .uncover

theorem leader_calm (hN : Y.N = N) (hT : Y.T = T) (h1 : T < L0 N) (hr : r < 7) (hr0 : 0 < r)
    (hY : Calm Y) (hrd : Y.probe = 1 ∨ rd Y co r = none) : leader deg rv Y co r = (Y, none) := by
  by_cases hp : Y.probe = 1
  · obtain ⟨h2, h3, h4⟩ := hY.busy hp
    rw [leader_expand hN hT h1 h2 hr (by omega) h3, expand_busy hp h4]
  · have hp0 : Y.probe = 0 := by have := hY.probe; omega
    have hrd := hrd.resolve_left hp
    unfold leader
    rw [ite_eq_right (by simp [hp0]), ite_eq_right (by simp; omega)]
    dsimp only
    rw [leader_start hN hT h1 (by rcases hY.mode with h | h | h <;> rw [h] <;> decide)]
    rcases hY.claim with hc | hc
    · rw [ite_eq_right (by simp [hc]), ite_eq_right (by simp [hc])]
      rcases hY.mode with h | h | h
      · rw [h]; dsimp only; rw [expand_none hp0 hrd]
      · rw [h]; dsimp only; unfold retStep; rw [hrd, ite_eq_right]
        simp only [Bool.and_eq_true, beq_iff_eq, not_and]; exact fun _ => by omega
      · rw [h]; dsimp only; unfold uncoverStep; rw [hrd]
    · rw [ite_eq_right (by simp [hc]), ite_eq_left (by simp [hc]), hrd]

theorem leader_move (hp : Y.probe = 0) (hc : Y.claim = 0) (hm : Y.mode ≠ .cover) :
    leader deg rv Y co 7 = (endLead Y, Y.mv) := by
  unfold leader
  rw [ite_eq_right (by simp [hp]), ite_eq_left (by rfl), ite_eq_right (by simp [hp])]
  unfold endLead
  cases hmv : Y.mv <;> simp [hc, hm]

end

/-! ## The rounds 0 to 6 -/

section
variable {sn : ℕ → Snap n D k} {N T₀ l r : ℕ} {ld : Fin k} {B : Fin k → Reg} {P : Fin k → Fin n}
  {b : Fin n} {Y Y' : Reg}

/-- One of the rounds 0 to 6; the leader does not move and gives no command. -/
theorem lead_round (hsn : SlotRun sn N T₀) (hr : r < 7)
    (h : St (sn 0) (sn r) l ld B P b (T₀ + r) r Y) (hC : Cast N l (· = ld) B)
    (hrole : Y.role = .lead) (hcmd : Y.cmd = .no) (hlab : Y'.lab = l) (hid : Y'.id = Y.id)
    (hY : ∀ co, CoOf (sn r) ld co →
      leader ((sn 0).G.degree b) (revN ((sn 0).G.rev b)) { Y with T := T₀ + r } co r =
      ({ Y' with T := T₀ + r }, none)) :
    St (sn 0) (sn (r + 1)) l ld B P b (T₀ + (r + 1)) (r + 1) Y' := by
  have h1 := hsn.lo
  have h2 := hsn.hi
  have h3 := hsn.div
  have hg := hsn.goods r (by omega)
  have hr' : (T₀ + r) % 8 = r := by omega
  have hR := hsn.round r (by omega)
  refine ⟨?_, ?_, ?_, hlab⟩
  · refine mid_step (T := T₀ + r) hR (hsn.graph r (by omega)) hg (by omega) (by omega) hr' hr h.mid hC ?_
    intro i hi _ _
    subst hi
    unfold Snap.role
    rw [h.reg]
    refine ⟨Or.inl hcmd, fun h4 => ?_⟩
    have h4 : Y.role = .stl := h4
    rw [hrole] at h4; cases h4
  all_goals
    have a1 : G0 N ≤ T₀ + r := by omega
    have a2 : T₀ + r + 1 < L0 N := by omega
    obtain ⟨co, hco, hreg, hpos⟩ := hR.step ld
    have hl : ((sn r).reg ld).role = .lead := by rw [h.reg]; exact hrole
    have hY := hY co hco
    unfold outOf at hreg hpos
    rw [core_lead (T := T₀ + r) (N := N) ((hg ld).lead hl) a1 a2, hr', h.reg, h.pos,
      hsn.graph r (by omega), hY] at hreg hpos
  · rw [hreg]
    change ({ Y' with T := T₀ + r + 1, id := Y.id } : Reg) = _
    rw [← hid]; rfl
  · exact hpos

/-- A leader that has done its work waits until round 7. -/
theorem calm_to7 (hsn : SlotRun sn N T₀) (hC : Cast N l (· = ld) B) (hrole : Y.role = .lead)
    (hcmd : Y.cmd = .no) (hN : Y.N = N) (hY : Calm Y) (hgot : Y.probe = 1 ∨ Y.got = true) :
    ∀ m r, 0 < r → r + m = 7 → St (sn 0) (sn r) l ld B P b (T₀ + r) r Y →
      St (sn 0) (sn 7) l ld B P b (T₀ + 7) 7 Y := by
  intro m
  induction m with
  | zero => intro r _ hr h; obtain rfl : r = 7 := by omega
            exact h
  | succ m ih =>
    intro r h0 hr h
    have h2 := hsn.hi
    refine ih (r + 1) (by omega) (by omega) (lead_round hsn (by omega) h hC hrole hcmd h.lab rfl ?_)
    intro co _
    exact leader_calm (Y := { Y with T := T₀ + r }) (N := N) (T := T₀ + r) hN rfl (by omega) (by omega) h0
      ⟨hY.1, hY.2, hY.3, hY.4⟩ (hgot.imp id fun g => rd_got (Or.inl g))

/-- What the register of the leader keeps in the rounds 0 to 6. -/
def Kept (L Y : Reg) : Prop :=
  Y.id = L.id ∧ Y.lab = L.lab ∧ Y.role = L.role ∧ Y.cmd = L.cmd ∧ Y.N = L.N

/-- **The rounds 0 to 6 of a leader in EXPAND at its site `w`**: at a first home it reads in round 0, at
a second home in round 4. -/
theorem reach7 (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ l ld b) {w : Site k}
    (hw : OwnSite (sn 0) l w) (hp : sitePos (sn 0) w = some b) {Z Y : Reg}
    (hZ : Kept ((sn 0).reg ld) Z) (hZg : Z.got = false) (hZc : Calm Z)
    (hY : Kept ((sn 0).reg ld) Y) (hYc : Calm Y) (hYg : Y.probe = 1 ∨ Y.got = true)
    (h1 : ∀ co c, CoOf (sn 0) ld co → rd { (sn 0).reg ld with T := T₀ } co 0 = some c →
      recHere c = siteRec (sn 0) w →
      leader ((sn 0).G.degree b) (revN ((sn 0).G.rev b)) { (sn 0).reg ld with T := T₀ } co 0 =
        ({ Y with T := T₀ }, none))
    (h2 : ∀ co, CoOf (sn 0) ld co → rd { (sn 0).reg ld with T := T₀ } co 0 = none →
      leader ((sn 0).G.degree b) (revN ((sn 0).G.rev b)) { (sn 0).reg ld with T := T₀ } co 0 =
        ({ Z with T := T₀ }, none))
    (h3 : ∀ co c T, T < L0 N → rd { Z with T := T } co 4 = some c → recHere c = siteRec (sn 0) w →
      leader ((sn 0).G.degree b) (revN ((sn 0).G.rev b)) { Z with T := T } co 4 =
        ({ Y with T := T }, none)) :
    St (sn 0) (sn 7) l ld (sn 0).reg (sn 0).pos b (T₀ + 7) 7 Y := by
  have b2 := hsn.hi
  obtain ⟨hN, -, -, -, hc⟩ := h.rest ld (by rw [h.lead]; decide)
  have hgot := (h.rest2 ld (by rw [h.lead]; decide)).2
  obtain ⟨z1, z2, z3, z4, z5⟩ := hZ
  obtain ⟨y1, y2, y3, y4, y5⟩ := hY
  have hYr : Y.role = .lead := y3.trans h.lead
  have hZr : Z.role = .lead := z3.trans h.lead
  obtain ⟨i, c⟩ := w
  cases c with
  | false =>
    refine calm_to7 hsn h.cast hYr (y4.trans hc) (y5.trans hN) hYc hYg 6 1 (by omega) rfl
      (lead_round (r := 0) hsn (by omega) h.st h.cast h.lead hc (y2.trans h.lab) y1 fun co hco => ?_)
    obtain ⟨c, g1, -, g3⟩ := read0 h hw hp h.lab hgot hgot hco T₀
    exact h1 co c hco g1 g3
  | true =>
    have s1 := lead_round (Y' := Z) (r := 0) hsn (by omega) h.st h.cast h.lead hc (z2.trans h.lab) z1
      fun co hco => h2 co hco (read0_none h hw hp h.lab hgot hgot hco T₀)
    have st : ∀ r, 0 < r → r < 4 → St (sn 0) (sn r) l ld (sn 0).reg (sn 0).pos b (T₀ + r) r Z →
        St (sn 0) (sn (r + 1)) l ld (sn 0).reg (sn 0).pos b (T₀ + (r + 1)) (r + 1) Z := by
      intro r q1 q2 q3
      refine lead_round hsn (by omega) q3 h.cast hZr (z4.trans hc) (z2.trans h.lab) rfl fun co _ => ?_
      exact leader_calm (Y := { Z with T := T₀ + r }) (N := N) (T := T₀ + r) (z5.trans hN) rfl (by omega) (by omega) q1
        ⟨hZc.1, hZc.2, hZc.3, hZc.4⟩ (Or.inr (rd_got (Or.inr ⟨by omega, by omega⟩)))
    have s4 := st 3 (by omega) (by omega) (st 2 (by omega) (by omega) (st 1 (by omega) (by omega) s1))
    refine calm_to7 hsn h.cast hYr (y4.trans hc) (y5.trans hN) hYc hYg 2 5 (by omega) rfl
      (lead_round (r := 4) hsn (by omega) s4 h.cast hZr (z4.trans hc) (y2.trans h.lab) (y1.trans z1.symm)
        fun co hco => ?_)
    obtain ⟨g1, -, g3⟩ := read4 h hw hp hZg hZr s4 hco (T₀ + 4)
    exact h3 co _ _ (by omega) g1 g3

/-- **Round 7, the leader moves on with its robots.** -/
theorem move8 (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ l ld b)
    (h7 : St (sn 0) (sn 7) l ld (sn 0).reg (sn 0).pos b (T₀ + 7) 7 Y) (hrole : Y.role = .lead)
    (hcmd : Y.cmd = .no) (hcar : Y.carry = true) (hp : Y.probe = 0) (hc : Y.claim = 0)
    (hm : Y.mode ≠ .cover) :
    Res (sn 0) (sn 8) l ld b (T₀ + 8) id Y := by
  have h1 := hsn.lo
  have h2 := hsn.hi
  have h3 := hsn.div
  have hg := hsn.goods 7 (by omega)
  have hr' : (T₀ + 7) % 8 = 7 := by omega
  have hR := hsn.round 7 (by omega)
  have hG := hsn.graph 7 (by omega)
  have hC := h.cast
  have hW := h.ways
  have hrole7 : (sn 7).role ld = .lead := by unfold Snap.role; rw [h7.reg]; exact hrole
  have hlab : ((sn 7).reg ld).lab = l := by rw [h7.reg]; exact h7.lab
  have hS : Still (sn 7) l (· = ld) 7 := by
    intro i hi _ _
    subst hi
    refine ⟨?_, fun h4 => by rw [hrole7] at h4; cases h4⟩
    rw [h7.reg]; exact Or.inl hcmd
  refine res_id (hsn.graph 8 le_rfl) h hrole h7.lab
    ⟨fun i hi h4 h5 => ?_, fun i hi h4 h5 => ?_, fun i hi h4 h5 => ?_, ?_⟩
  · rw [(endReg_role _).1] at h4
    rw [(endReg_role _).2] at h5
    obtain ⟨h6, h8⟩ := mid_stl hR hG hg (by omega) (by omega) hr' h7.mid hC hS i hi h4 h5
    rw [ite_eq_left rfl] at h6
    exact ⟨h6, h8.trans (hW.home i hi h4 h5)⟩
  · rw [(endReg_role _).1] at h4
    rw [(endReg_role _).2] at h5
    have h8 := endReg_free h4
    have h9 := h.free_pos i h4 h5
    obtain ⟨h6, h10⟩ := mid_free_end (q := Y.mv) hR hG hg (by omega) (by omega) hr' h7.mid hC hS i hi
      h4 h5 (by
        intro j hj _ _
        subst hj
        rw [h7.reg]; exact ⟨hp, hc, hcar, rfl⟩)
      ⟨ld, rfl, hrole7, hlab, h7.pos.trans h9.symm⟩
    dsimp only
    rw [h8, h6, h10, h9]
    exact ⟨rfl, rfl⟩
  · rw [(endReg_role _).1, (endReg_role _).2]
    refine mid_back hR hg (by omega) (by omega) h7.mid (fun j hj _ _ => ?_) i hi h4 h5
    subst hj
    rw [h7.reg]
    change Y.cmd ≠ _
    rw [hcmd]; decide
  · obtain ⟨co, hco, hreg, hpos⟩ := hR.step ld
    unfold outOf at hreg hpos
    rw [core_lead ((hg ld).lead hrole7) (by omega) (by omega), hr', h7.reg,
      leader_move (Y := { Y with T := T₀ + 7 }) hp hc hm] at hreg hpos
    refine ⟨hreg, ?_⟩
    rw [hpos, h7.pos, goTo_congr hG]

end

/-! ## Closed trees -/

section
variable {S S' : Snap n D k} {l : ℕ} {door : Prop} {r : Site k} {τ : Kids (Site k)}

theorem closedTo_moved {σ : Site k → Site k} (hG : S'.G = S.G) (h : Moved S S' l σ) {v : Fin n} {d : ℕ} :
    ClosedTo S' l v d ↔ ClosedTo S l v d := by
  unfold ClosedTo
  simp only [hop_congr hG, h.own_iff]

theorem hop_valid {S : Snap n D k} {v : Fin n} {p : ℕ} (h : p < S.G.degree v) :
    ∃ u, S.hop v p = some u := by
  have h1 := S.G.degree_le v
  exact ⟨_, by unfold Snap.hop; rw [dite_eq_left (by omega), ite_eq_left h]⟩

/-- An entry that comes back to a site other than the start has an earlier first entry. -/
def Firsts (P : Site k → Prop) : List (Visit (Site k)) → Prop
  | [] => True
  | v :: m => (v.came ≠ none → P v.site) ∧ Firsts (fun x => P x ∨ (v.came = none ∧ x = v.site)) m

theorem Firsts.mono : ∀ {m : List (Visit (Site k))} {P Q : Site k → Prop}, (∀ x, P x → Q x) →
    Firsts P m → Firsts Q m
  | [], _, _, _, _ => trivial
  | _ :: _, _, _, h, h1 => ⟨fun g => h _ (h1.1 g), Firsts.mono (fun _ => Or.imp (h _) id) h1.2⟩

theorem Firsts.append : ∀ {m m' : List (Visit (Site k))} {P : Site k → Prop}, Firsts P m →
    Firsts P m' → Firsts P (m ++ m')
  | [], _, _, _, h => h
  | _ :: _, _, _, h1, h2 => ⟨h1.1, Firsts.append h1.2 (h2.mono fun _ => Or.inl)⟩

theorem walk_firsts (F : Kids (Site k)) : ∀ y d (P : Site k → Prop), P y → Firsts P (F.walk y d) := by
  induction F with
  | nil => intros; trivial
  | node x a b iha ihb =>
    intro y d P hy
    refine ⟨fun g => absurd rfl g, Firsts.append (iha _ _ _ (Or.inr ⟨rfl, rfl⟩)) ⟨fun _ => Or.inl hy, ?_⟩⟩
    exact ihb _ _ _ (Or.inl (Or.inl hy))

theorem Firsts.get : ∀ {pre post : List (Visit (Site k))} {v : Visit (Site k)} {P : Site k → Prop},
    Firsts P (pre ++ v :: post) → v.came ≠ none →
      P v.site ∨ ∃ z ∈ pre, z.came = none ∧ z.site = v.site
  | [], _, _, _, h, hv => Or.inl (h.1 hv)
  | x :: pre, _, _, _, h, hv => by
    rcases Firsts.get h.2 hv with (h1 | ⟨h1, h2⟩) | ⟨z, h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨x, List.mem_cons_self .., h1, h2.symm⟩
    · exact Or.inr ⟨z, List.mem_cons_of_mem _ h1, h2⟩

/-- When the tour comes back to a site, it has entered it before. -/
theorem tour_first (hT : TreeInv S l none door r τ) {pre post : List (Visit (Site k))}
    {v : Visit (Site k)} (h : τ.tour = pre ++ v :: post) (hv : v.came ≠ none) :
    ∃ z ∈ pre, z.came = none ∧ z.site = v.site := by
  obtain ⟨a, ha, -⟩ := hT.shape
  have h1 : Firsts (fun _ => False) τ.tour := by
    rw [ha]; exact ⟨fun g => absurd rfl g, walk_firsts a _ _ _ (Or.inr ⟨rfl, rfl⟩)⟩
  rw [h] at h1
  exact (h1.get hv).resolve_left id

/-- The tour enters every site. -/
theorem tour_enters (hT : TreeInv S l none door r τ) {x : Site k} (hx : OwnSite S l x) :
    ∃ v ∈ τ.tour, v.site = x ∧ v.came = none := by
  obtain ⟨v, h1, h2⟩ := tour_all hT hx
  by_cases h3 : v.came = none
  · exact ⟨v, h1, h2, h3⟩
  · obtain ⟨pre, post, h4⟩ := List.append_of_mem h1
    obtain ⟨z, h5, h6, h7⟩ := tour_first hT h4 h3
    exact ⟨z, by rw [h4]; simp [h5], h7.trans h2, h6⟩

/-- **A tree with a robot left is not closed** in a connected graph with room for all robots. -/
theorem not_closed (hc : ∀ u v, Relation.ReflTransGen (PortAdj S.G) u v) (hk : k ≤ n)
    (hT : TreeInv S l none door r τ) (hlt : τ.sites.length < crew S l) {b : Fin n} (hb : Own S l b)
    (hcl : ∀ x v, OwnSite S l x → sitePos S x = some v → ClosedTo S l v (S.G.degree v)) : False := by
  have hall : ∀ v, Own S l v := by
    intro v
    induction hc b v with
    | refl => exact hb
    | tail _ h2 ih =>
      obtain ⟨q, h3, h4⟩ := h2
      obtain ⟨x, h5, h6⟩ := ih
      obtain ⟨u, h7, h8⟩ := hcl x _ h5 h6 q.val h3
      unfold Snap.hop at h7
      rw [dite_eq_left q.isLt, ite_eq_left h3] at h7
      rw [← h4, show S.G.nbr _ q = u from Option.some.inj h7]
      exact h8
  choose f hf using hall
  have h1 : Function.Injective f := fun u v h => by
    have := (hf u).2; rw [h, (hf v).2] at this; exact (Option.some.inj this).symm
  have h2 : (Finset.univ.image f).card = n := by
    rw [Finset.card_image_of_injective _ h1]; simp
  have h3 : (Finset.univ.image f).card ≤ τ.sites.toFinset.card := Finset.card_le_card fun x hx => by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
    exact List.mem_toFinset.2 ((hT.all _).2 (hf v).1)
  have h4 := List.toFinset_card_le τ.sites
  have h5 : crew S l ≤ k := by
    unfold crew; exact (Finset.card_le_univ _).trans (by simp)
  omega

end

/-- **`LeadInv` after a slot** in which the leader ends without a probe or a claim; its numbers may be
new.  (`SyncLinearGrow.leadInv_res` is for unchanged numbers.) -/
theorem leadInv_new {S S' : Snap n D k} {N l : ℕ} {ld : Fin k} {b b' : Fin n} {j T' : ℕ} {Y : Reg}
    {r w₁ : Site k} {τ : Kids (Site k)}
    (hG : S'.G = S.G) (hR : Res S S' l ld b T' id Y)
    (hT : TreeInv S l none (Y.ev = .meet) r τ) (hlen : τ.sites.length = Y.t)
    (hs : crew S l = Y.s) (hF : ∀ u, Foreign S l u → Foreign S' l u)
    (hl : Y.lab = l) (hp : Y.probe = 0) (hc : Y.claim = 0) (hE : EventOk N Y)
    (hw : OwnSite S l w₁) (hwp : sitePos S w₁ = some b') (hb : goTo S b Y.mv = b')
    (hmode : ModeInv S' j ld b' w₁ r τ) : LeadInv S' N j ld := by
  have e1 : (S'.reg ld).lab = l := by rw [hR.lead.1]; exact hl
  have e2 : (S'.reg ld).probe = 0 := by rw [hR.lead.1]; exact hp
  have e3 : (S'.reg ld).claim = 0 := by rw [hR.lead.1]; exact hc
  have e4 : (S'.reg ld).t = Y.t := by rw [hR.lead.1]; rfl
  have e5 : (S'.reg ld).s = Y.s := by rw [hR.lead.1]; rfl
  have e6 : (S'.reg ld).ev = Y.ev := by rw [hR.lead.1]; rfl
  have e7 : EventOk N (S'.reg ld) := by rw [hR.lead.1]; exact hE
  unfold LeadInv
  dsimp only
  refine ⟨b', w₁, r, τ, ?_, ?_, ?_, ?_, ?_, ?_, e7, ?_⟩
  · rw [e1]; exact (hR.moved.own w₁ hw).1
  · exact (hR.moved.own w₁ hw).2.2.trans hwp
  · rw [ite_eq_right (by rw [e2, e3]; decide)]
    exact hR.lead.2.trans hb
  · rw [ite_eq_right (by rw [e3]; simp), e1, e6]
    have := treeInv_moved hG hR.moved (fun _ => hF) hT
    rwa [kmap_id] at this
  · rw [ite_eq_right (by rw [e3]; simp), e4, hlen]; rfl
  · rw [ite_eq_right (by rw [e3]; simp), e5, e1]
    exact (crew_congr hR.same).trans hs
  · unfold ModeInv at hmode
    exact hmode

end

section
/-! ## The tour of EXPAND -/

/-- The tree and the tour of a leader in EXPAND, with the numbers of the register `L`; the leader is at
the entry `v`, at the node `b`, and every site entered before is closed. -/
structure Exp (S : Snap n D k) (L : Reg) (b : Fin n) (w r : Site k) (τ : Kids (Site k))
    (pre : List (Visit (Site k))) (v : Visit (Site k)) (post : List (Visit (Site k))) : Prop where
  site : OwnSite S L.lab w
  node : sitePos S w = some b
  tree : TreeInv S L.lab none False r τ
  len : τ.sites.length = L.t
  crew : crew S L.lab = L.s
  mode : L.mode = .expand
  ev : L.ev = .no
  cov : covered τ = (L.t - L.added) / 2
  quota : L.quota = (L.t - L.added + 3) / 4
  tour : τ.tour = pre ++ v :: post
  vsite : v.site = w
  dep : L.dep = v.dep
  down : L.down = v.came.isNone
  closed : ∀ z ∈ pre, z.came = none →
    ∃ x, sitePos S z.site = some x ∧ ClosedTo S L.lab x (S.G.degree x)

/-- A leader between two actions: nothing is pending. -/
structure Free (L : Reg) : Prop where
  role : L.role = .lead
  carry : L.carry = true
  cmd : L.cmd = .no
  transit : L.transit = false
  ok : L.ok = 0
  mv : L.mv = none
  claim : L.claim = 0

section
variable {sn : ℕ → Snap n D k} {N T₀ j : ℕ} {ld : Fin k} {b : Fin n} {w r : Site k} {τ : Kids (Site k)}
  {pre post : List (Visit (Site k))} {v : Visit (Site k)} {L : Reg}

theorem eventOk_no (h1 : L.ev = .no) (h2 : L.t < L.s) (h3 : L.s < 2 * N) : EventOk N L := by
  unfold EventOk; rw [h1]; exact ⟨h2, h3⟩

/-- **One step of the EXPAND tour**: the site of `v` is closed, and the leader goes to the next entry. -/
theorem tour_step_next (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ ((sn 0).reg ld).lab ld b)
    (hc : ∀ u v, Relation.ReflTransGen (PortAdj (sn 0).G) u v) (hk : k ≤ n)
    (hl : L.lab = ((sn 0).reg ld).lab) (hE : Exp (sn 0) L b w r τ pre v post) (hL : Free L)
    (hp : L.probe = 0) (hsc : L.scan = 0) (hadd : L.added < L.quota) (hlt : L.t < L.s)
    (hsm : L.s < 2 * N) (hcl : ClosedTo (sn 0) L.lab b ((sn 0).G.degree b))
    (h7 : St (sn 0) (sn 7) ((sn 0).reg ld).lab ld (sn 0).reg (sn 0).pos b (T₀ + 7) 7
      (tourRes L (nxt (sn 0) v) (siteRec (sn 0) w))) :
    TreeNext (sn 0) (sn 8) N (j + 1) ld := by
  have hG := hsn.graph 8 le_rfl
  have hcl' : ∀ z ∈ pre ++ [v], z.came = none →
      ∃ x, sitePos (sn 0) z.site = some x ∧ ClosedTo (sn 0) L.lab x ((sn 0).G.degree x) := by
    intro z hz hz'
    rcases List.mem_append.1 hz with hz | hz
    · exact hE.closed z hz hz'
    · rw [List.mem_singleton.1 hz, hE.vsite]; exact ⟨b, hE.node, hcl⟩
  have fin : ∀ (Y : Reg) w' post' b', post = w' :: post' → sitePos (sn 0) w'.site = some b' →
      St (sn 0) (sn 7) ((sn 0).reg ld).lab ld (sn 0).reg (sn 0).pos b (T₀ + 7) 7 Y →
      goTo (sn 0) b Y.mv = b' → Free { Y with mv := none } → Y.probe = 0 → Y.scan = 0 → Y.lab = L.lab →
      Y.t = L.t → Y.s = L.s → Y.added = L.added → Y.quota = L.quota → Y.ev = .no → Y.mode = .expand →
      newDep Y = w'.dep → Y.down = w'.came.isNone → (w'.came ≠ none → Y.nx = nxt (sn 0) w') →
      TreeNext (sn 0) (sn 8) N (j + 1) ld := by
    intro Y w' post' b' q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17
    have hR := move8 hsn h q3 q5.role q5.cmd q5.carry q6 q5.claim (by rw [q14]; decide)
    have hw' : w' ∈ τ.tour := by rw [hE.tour, q1]; simp
    obtain ⟨o1, o2⟩ := tour_own hE.tree hw'
    have hYl : Y.lab = ((sn 0).reg ld).lab := q8.trans hl
    rw [hl] at o1 o2
    refine next_of_res h hR q5.role q5.transit q5.ok (fun i => (slot_hist hsn 8 le_rfl i).2.1) fun hF => ?_
    have hev : (Y.ev = .meet) = False := by rw [q13]; simp
    refine leadInv_new (w₁ := w'.site) (r := r) (τ := τ) hG hR (by rw [hev, ← hl]; exact hE.tree)
      (by rw [q9]; exact hE.len) (by rw [q10, ← hl]; exact hE.crew) hF hYl q6 q5.claim
      (eventOk_no q13 (by omega) (by omega)) o1 q2 q4 ?_
    have hrs := res_resting (b' := b') h (by exact q5.role) hYl hR q4
    have hmode : ((sn 8).reg ld).mode = .expand := by rw [hR.lead.1]; exact q14
    unfold ModeInv
    rw [hmode]
    unfold ExpandInv
    dsimp only
    have e0 : ((sn 8).reg ld).lab = L.lab := by rw [hR.lead.1]; exact q8
    have hM : Moved (sn 0) (sn 8) L.lab id := by rw [hl]; exact hR.moved
    have hx : ∀ z x, OwnSite (sn 0) L.lab z → sitePos (sn 0) z = some x → sitePos (sn 8) z = some x :=
      fun z x g1 g2 => ((hM.own z g1).2.2).trans g2
    refine ⟨by rw [hR.lead.1]; exact q13, ?_, ?_, ?_, ⟨pre ++ [v], w', post', by rw [hE.tour, q1]; simp, rfl,
      ⟨?_, ?_, fun g => ?_⟩, fun z hz hz' => ?_, fun g => ⟨?_, ?_, ?_⟩⟩, Or.inl ⟨?_, ?_, ?_, hrs⟩⟩
    · rw [hR.lead.1]; change _ = (Y.t - Y.added) / 2; rw [q9, q11]; exact hE.cov
    · rw [hR.lead.1]; change Y.quota = (Y.t - Y.added + 3) / 4; rw [q9, q11, q12]; exact hE.quota
    · rw [hR.lead.1]; change Y.added < Y.quota; omega
    · rw [hR.lead.1]; exact q15
    · rw [hR.lead.1]; exact q16
    · rw [hR.lead.1]; change Y.nx = _; rw [q17 g]
      have := nxt_vmap hR.moved o1 o2
      have e : vmap id w' = w' := by unfold vmap; cases w'; simp
      rw [e] at this; exact this.symm
    · obtain ⟨x, g1, g2⟩ := hcl' z hz hz'
      have hzt : z ∈ τ.tour := by
        rw [hE.tour]; rcases List.mem_append.1 hz with hz | hz
        · simp [hz]
        · simp [List.mem_singleton.1 hz]
      refine ⟨x, hx _ _ (tour_own hE.tree hzt).1 g1, ?_⟩
      rw [e0, hG]; exact (closedTo_moved hG hM).2 g2
    · rw [hR.lead.1]; exact q6
    · rw [hR.lead.1]; exact q5.claim
    · obtain ⟨z, g1, g2, g3⟩ := tour_first (pre := pre ++ [v]) (post := post') hE.tree
        (by rw [hE.tour, q1]; simp) g
      obtain ⟨x, g4, g5⟩ := hcl' z g1 g2
      rw [g3, q2] at g4; cases g4
      rw [e0, hG]; exact (closedTo_moved hG hM).2 g5
    · rw [hR.lead.1]; exact q6
    · rw [hR.lead.1]; exact q5.claim
    · rw [hR.lead.1]; exact q7
  rcases tour_next hE.tree hE.tour with ⟨q1, q2, q3⟩ | ⟨w', post', q1, q2⟩
  · exfalso
    refine not_closed hc hk hE.tree (by rw [hE.len, hE.crew]; exact hlt) ⟨w, hE.site, hE.node⟩ ?_
    intro x u hx hu
    obtain ⟨z, g1, g2, g3⟩ := tour_enters hE.tree hx
    rw [hE.tour, q1] at g1
    obtain ⟨x', g4, g5⟩ := hcl' z g1 g3
    rw [g2, hu] at g4; cases g4
    exact g5
  · rcases q2 with ⟨p, x, u, g1, g2, g3, g4, g5, g6⟩ | ⟨g1, g2, g3, p, u, v', g4, g5, g6, g7⟩
    · rw [hE.vsite, hE.node] at g4; cases g4
      rw [g1] at h7
      refine fin _ w' post' u q1 g6 h7 (goTo_hop g5) ⟨hL.1, hL.2, hL.3, hL.4, hL.5, rfl, hL.7⟩ hp hsc rfl rfl
        rfl rfl rfl hE.ev hE.mode ?_ (by rw [g2]; rfl) (fun g => absurd g2 g)
      change L.dep + 1 = _
      rw [g3, hE.dep]
    · rw [hE.vsite] at g4 g5
      rw [hE.node] at g5; cases g5
      have hd : ¬ (L.dep == 0) = true := by rw [hE.dep, g2]; simp
      rw [g1] at h7
      unfold tourRes at h7
      dsimp only at h7
      rw [ite_eq_right hd] at h7
      refine fin _ w' post' v' q1 g6 h7 (by change goTo _ _ (siteRec (sn 0) w).par = _; rw [g4]; exact goTo_hop g7)
        ⟨hL.1, hL.2, hL.3, hL.4, hL.5, rfl, hL.7⟩ hp hsc rfl rfl
        rfl rfl rfl hE.ev hE.mode ?_ (by rw [g3]; rfl) (fun _ => ?_)
      · unfold newDep goUp
        dsimp only
        rw [g4]
        simp only [Option.isNone_some, Bool.false_eq_true, ite_false]
        change L.dep - 1 = _
        rw [hE.dep, g2]; rfl
      · unfold nxt; rw [g3]; dsimp only; rw [hE.vsite]; rfl

/-- **The end of an EXPAND tour** with an event other than `meet`: the leader begins the way back, or
UNCOVER if it is at the root. -/
theorem event_next (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ ((sn 0).reg ld).lab ld b)
    (hl : L.lab = ((sn 0).reg ld).lab) (hE : Exp (sn 0) L b w r τ pre v post) (hL : Free L)
    (hp : L.probe = 0) {e : Ev} (he : e ≠ .no) (he' : e ≠ .meet) (hev : EventOk N { L with ev := e })
    (h7 : St (sn 0) (sn 7) ((sn 0).reg ld).lab ld (sn 0).reg (sn 0).pos b (T₀ + 7) 7 (event L e)) :
    TreeNext (sn 0) (sn 8) N (j + 1) ld := by
  have hG := hsn.graph 8 le_rfl
  have hvt : v ∈ τ.tour := by rw [hE.tour]; simp
  have hnd : ∀ Y : Reg, Y.mv = none → newDep Y = Y.dep := fun Y g => by unfold newDep; rw [g]; rfl
  have hT : ∀ Y : Reg, Y.ev = e → TreeInv (sn 0) ((sn 0).reg ld).lab none (Y.ev = .meet) r τ := by
    intro Y g
    have : (Y.ev = .meet) = False := by rw [g]; simpa using he'
    rw [this, ← hl]; exact hE.tree
  unfold event at h7
  by_cases hd : L.dep = 0
  · rw [ite_eq_left (by simp [hd])] at h7
    have hR := move8 hsn h h7 hL.role hL.cmd hL.carry hp hL.claim (by simp [startTour])
    have hgo : goTo (sn 0) b (startTour { L with ev := e, scan := 0 } .uncover).mv = b := by
      change goTo _ _ L.mv = b; rw [hL.mv]; rfl
    refine next_of_res h hR hL.role hL.transit hL.ok (fun i => (slot_hist hsn 8 le_rfl i).2.1) fun hF => ?_
    refine leadInv_new (w₁ := w) (r := r) (τ := τ) hG hR (hT _ rfl) hE.len (by rw [← hl]; exact hE.crew) hF hl hp
      hL.claim hev (by rw [← hl]; exact hE.site) hE.node hgo ?_
    have hrs := res_resting (b' := b) h (by exact hL.role) (by exact hl) hR hgo
    have hmode : ((sn 8).reg ld).mode = .uncover := by rw [hR.lead.1]; rfl
    unfold ModeInv
    rw [hmode]
    obtain ⟨a, ha, -⟩ := hE.tree.shape
    refine ⟨hrs, by rw [hR.lead.1]; exact hp, by rw [hR.lead.1]; exact hL.claim, by rw [hR.lead.1]; exact he,
      [], ⟨r, 0, none⟩, Kids.walk r 0 a, by rw [ha]; rfl, ?_, ⟨?_, by rw [hR.lead.1]; rfl, fun g => absurd rfl g⟩,
      fun z hz => (List.not_mem_nil hz).elim⟩
    · exact (tour_root hE.tree hvt (hE.dep.symm.trans hd)).symm.trans hE.vsite
    · rw [hR.lead.1]; exact (hnd _ hL.mv).trans hd
  · rw [ite_eq_right (by simp [hd])] at h7
    have hR := move8 hsn h h7 hL.role hL.cmd hL.carry hp hL.claim (by simp)
    have hgo : goTo (sn 0) b ({ L with ev := e, scan := 0, mode := .ret } : Reg).mv = b := by
      change goTo _ _ L.mv = b; rw [hL.mv]; rfl
    refine next_of_res h hR hL.role hL.transit hL.ok (fun i => (slot_hist hsn 8 le_rfl i).2.1) fun hF => ?_
    refine leadInv_new (w₁ := w) (r := r) (τ := τ) hG hR (hT _ rfl) hE.len (by rw [← hl]; exact hE.crew) hF hl hp
      hL.claim hev (by rw [← hl]; exact hE.site) hE.node hgo ?_
    have hrs := res_resting (b' := b) h (by exact hL.role) (by exact hl) hR hgo
    have hmode : ((sn 8).reg ld).mode = .ret := by rw [hR.lead.1]; rfl
    unfold ModeInv
    rw [hmode]
    refine ⟨hrs, by rw [hR.lead.1]; exact hp, by rw [hR.lead.1]; exact hL.claim, by rw [hR.lead.1]; exact he, ?_,
      v, hvt, hE.vsite, ?_⟩
    · rw [hR.lead.1, hE.cov]; change _ ≤ L.t; omega
    · rw [hR.lead.1]; exact (hnd _ hL.mv).trans hE.dep

end

end

section
/-! ## Slots in which the robots probe -/

theorem co_count {S : Snap n D k} {i : Fin k} {co : List Reg} (h : CoOf S i co) (p : Reg → Bool) :
    (co.filter p).length =
      (Finset.univ.filter fun j => (j ≠ i ∧ S.pos j = S.pos i) ∧ p (S.reg j) = true).card := by
  unfold CoOf at h
  rw [(h.filter p).length_eq, List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup ((Finset.nodup_toList _).filter _)]
  congr 1
  ext j
  simp

/-- What the slot lemmas need about a tree at a slot boundary, wherever its robots are. -/
structure TreeAt (S : Snap n D k) (N T l : ℕ) (ld : Fin k) : Prop where
  lead : S.role ld = .lead
  lab : (S.reg ld).lab = l
  only : ∀ i, S.role i = .lead → (S.reg i).lab = l → i = ld
  rest : ∀ i, S.role i ≠ .neu → (S.reg i).N = N ∧ (S.reg i).T = T ∧ (S.reg i).transit = false ∧
    (S.reg i).walk = false ∧ (S.reg i).cmd = .no
  rest2 : ∀ i, S.role i ≠ .neu → (S.reg i).mv = none ∧ (S.reg i).got = false
  home : ∀ i, S.role i = .stl → (S.reg i).here = 1 ∧ (S.reg i).plen ≤ 3 ∧
    (S.reg i).trip = if (S.reg i).two then 2 else 0
  paths : ∀ i, IsSite S (i, true) →
    ∃ u, sitePos S (i, true) = some u ∧ pathEnd S u (backs (S.reg i)) = some (S.pos i)
  apart : ∀ x y v, IsSite S x → IsSite S y → sitePos S x = some v → sitePos S y = some v → x = y
  ids : ∀ i j, (S.reg i).id = (S.reg j).id → i = j

theorem treeAt_of_ok {S : Snap n D k} {N T l : ℕ}
    {ld : Fin k} {b : Fin n} (h : TreeOk S N T l ld b) : TreeAt S N T l ld :=
  ⟨h.lead, h.lab, h.only, h.rest, h.rest2, h.home, h.paths, h.apart, h.ids⟩

/-- Nothing is pending in a register. -/
def Quiet (a : Reg) : Prop := a.transit = false ∧ a.mv = none ∧ a.cmd = .no ∧ a.got = false

/-- **A slot that changes no settled robot of the tree**: the others keep their role. -/
structure Still8 (S S' : Snap n D k) (l : ℕ) (ld : Fin k) (T' : ℕ) : Prop where
  stl : ∀ i, S.role i = .stl → (S.reg i).lab = l → S'.reg i = { S.reg i with T := T' } ∧ S'.pos i = S.pos i
  free : ∀ i, S.role i = .free → (S.reg i).lab = l → S'.role i = .free ∧ Quiet (S'.reg i)
  lead : S'.role ld = .lead ∧ Quiet (S'.reg ld)
  neu : ∀ i, S.role i = .neu → S'.role i ≠ .neu → (S'.reg i).lab ≠ l
  keep : ∀ i, S.role i ≠ .neu → S'.role i ≠ .neu ∧ (S'.reg i).lab = (S.reg i).lab

section
variable {S S' : Snap n D k} {N T T' l j : ℕ} {ld : Fin k}

theorem mate_def (h : TreeAt S N T l ld) (i : Fin k) :
    Mate S ld i ↔ S.role i = .free ∧ (S.reg i).lab = l := by
  unfold Mate mate Snap.role
  simp only [Bool.and_eq_true, beq_iff_eq, h.lab]
  constructor
  · exact fun g => g.1
  · exact fun g => ⟨g, by rw [(h.rest i (by unfold Snap.role; rw [g.1]; decide)).2.2.1]; rfl⟩

theorem Still8.back (hS : Still8 S S' l ld T') (i : Fin k) (h1 : S'.role i ≠ .neu)
    (h2 : (S'.reg i).lab = l) : S.role i ≠ .neu ∧ (S.reg i).lab = l := by
  have h3 : S.role i ≠ .neu := fun g => hS.neu i g h1 h2
  exact ⟨h3, (hS.keep i h3).2.symm.trans h2⟩

theorem Still8.same (hS : Still8 S S' l ld T') (i : Fin k) :
    (S'.role i ≠ .neu ∧ (S'.reg i).lab = l) ↔ (S.role i ≠ .neu ∧ (S.reg i).lab = l) :=
  ⟨fun g => hS.back i g.1 g.2, fun g => ⟨(hS.keep i g.1).1, (hS.keep i g.1).2.trans g.2⟩⟩

/-- The role before the slot. -/
theorem Still8.role (hS : Still8 S S' l ld T') (h : TreeAt S N T l ld) (i : Fin k)
    (h1 : S'.role i ≠ .neu) (h2 : (S'.reg i).lab = l) : S'.role i = S.role i := by
  obtain ⟨h3, h4⟩ := hS.back i h1 h2
  cases h5 : S.role i with
  | neu => exact absurd h5 h3
  | stl => unfold Snap.role; rw [(hS.stl i h5 h4).1]; exact h5
  | free => exact (hS.free i h5 h4).1
  | lead => rw [h.only i h5 h4]; exact hS.lead.1

theorem Still8.moved (hS : Still8 S S' l ld T') (h : TreeAt S N T l ld) (hG : S'.G = S.G) :
    Moved S S' l id := by
  refine moved_id hG fun i hi => ⟨T', ?_⟩
  rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hS.stl i h1 h2
  · have h3 := hS.role h i (by rw [h1]; decide) h2
    exact hS.stl i (h3.symm.trans h1) (hS.back i (by rw [h1]; decide) h2).2

theorem Still8.mate_iff (hS : Still8 S S' l ld T') (h : TreeAt S N T l ld) (i : Fin k) :
    Mate S' ld i ↔ Mate S ld i := by
  have hl : (S'.reg ld).lab = l := (hS.keep ld (by rw [h.lead]; decide)).2.trans h.lab
  rw [mate_def h]
  constructor
  · intro g
    unfold Mate mate at g
    simp only [Bool.and_eq_true, beq_iff_eq, hl] at g
    have g1 : S'.role i = .free := g.1.1
    have g2 := hS.role h i (by rw [g1]; decide) g.1.2
    exact ⟨g2.symm.trans g1, (hS.back i (by rw [g1]; decide) g.1.2).2⟩
  · intro g
    obtain ⟨g1, g2⟩ := hS.free i g.1 g.2
    have g3 := (hS.keep i (by rw [g.1]; decide)).2.trans g.2
    unfold Mate mate
    unfold Snap.role at g1
    simp [g1, g3, hl, g2.1]

theorem Still8.next (hS : Still8 S S' l ld T') (h : TreeAt S N T l ld) (hG : S'.G = S.G)
    (hok : (S'.reg ld).ok = 0)
    (hn : (∀ u, Foreign S l u → Foreign S' l u) → LeadInv S' N j ld) : TreeNext S S' N j ld := by
  obtain rfl := h.lab
  refine ⟨⟨id, hS.moved h hG⟩, hS.same, fun i h1 h2 => ?_, fun i h1 h2 => ?_, fun hF =>
    Or.inl ⟨hS.lead.1, hn hF, fun _ => hok⟩⟩
  · obtain ⟨h3, h4⟩ := hS.back i h1 h2
    cases h5 : S.role i with
    | neu => exact absurd h5 h3
    | stl =>
      have h6 := h.rest i h3
      have h7 := h.rest2 i h3
      rw [(hS.stl i h5 h4).1]; exact ⟨h6.2.2.1, h7.1, h6.2.2.2.2, h7.2⟩
    | free => exact (hS.free i h5 h4).2
    | lead => rw [h.only i h5 h4]; exact hS.lead.2
  · have h3 := (hS.role h i (by rw [h1]; decide) h2).symm.trans h1
    obtain ⟨h4, h5⟩ := hS.stl i h3 (hS.back i (by rw [h1]; decide) h2).2
    rw [h4]; exact ⟨h.home i h3, fun _ => ⟨T', rfl, h5⟩⟩

/-- What a probing leader keeps. -/
structure Holds (L L' : Reg) : Prop where
  lab : L'.lab = L.lab
  t : L'.t = L.t
  s : L'.s = L.s
  added : L'.added = L.added
  quota : L'.quota = L.quota
  ev : L'.ev = L.ev
  mode : L'.mode = L.mode
  dep : L'.dep = L.dep
  down : L'.down = L.down
  vf : L'.vf = L.vf
  off : L'.off = L.off
  scan : L'.scan = L.scan
  claim : L'.claim = 0

/-- **`LeadInv` for a leader that probes.** -/
theorem probing_inv (hS : Still8 S S' l ld T') (h : TreeAt S N T l ld) (hG : S'.G = S.G) {L : Reg}
    (hl : L.lab = l) {b : Fin n} {w r : Site k} {τ : Kids (Site k)} {pre post : List (Visit (Site k))}
    {v : Visit (Site k)} (hE : Exp S L b w r τ pre v post) (hlt : L.t < L.s) (hsm : L.s < 2 * N)
    (hadd : L.added < L.quota) (hv : v.came = none) (hoff : L.off < S.G.degree b) (hsc : L.scan ≤ 1)
    (hcl : ClosedTo S L.lab b L.off) (hF : ∀ u, Foreign S l u → Foreign S' l u) (hL : Holds L (S'.reg ld))
    (hpos : if (S'.reg ld).probe = 2 then ∃ q, (S'.reg ld).retp = some q ∧ S'.hop (S'.pos ld) q = some b
      else S'.pos ld = b) (hP : ProbeInv S' ld b w) : LeadInv S' N j ld := by
  have hM := hS.moved h hG
  obtain rfl := hl
  have hc3 : ¬ (S'.reg ld).claim = 3 := by rw [hL.claim]; decide
  have hc4 : ¬ (S'.reg ld).claim = 4 := by rw [hL.claim]; decide
  have hev : (S'.reg ld).ev = .no := hL.ev.trans hE.ev
  unfold LeadInv
  dsimp only
  refine ⟨b, w, r, τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hL.lab]; exact (hM.own w hE.site).1
  · exact (hM.own w hE.site).2.2.trans hE.node
  · simp only [hc3, or_false]; exact hpos
  · rw [ite_eq_right (by simp [hc3, hc4]), hL.lab, hev]
    have := treeInv_moved hG hM (fun g => g.elim) hE.tree
    rw [kmap_id] at this
    simpa using this
  · rw [ite_eq_right (by simp [hc4]), hL.t, hE.len]; rfl
  · rw [ite_eq_right (by simp [hc4]), hL.s, hL.lab]
    exact (crew_congr hS.same).trans hE.crew
  · exact eventOk_no hev (by rw [hL.t, hL.s]; exact hlt) (by rw [hL.s]; exact hsm)
  · rw [hL.mode, hE.mode]
    dsimp only
    unfold ExpandInv
    dsimp only
    rw [hL.t, hL.added, hL.quota, hL.lab, hL.off, hL.scan]
    refine ⟨hev, hE.cov, hE.quota, hadd, ⟨pre, v, post, hE.tour, hE.vsite, ⟨hL.dep.trans hE.dep,
      hL.down.trans hE.down, fun g => absurd hv g⟩, fun z hz hz' => ?_, fun g => absurd hv g⟩,
      Or.inr ⟨by rw [hG]; exact hoff, hsc, (closedTo_moved hG hM).2 hcl, Or.inl ⟨hL.claim, hP⟩⟩⟩
    obtain ⟨x, g1, g2⟩ := hE.closed z hz hz'
    have hzt : z ∈ τ.tour := by rw [hE.tour]; simp [hz]
    refine ⟨x, ((hM.own _ (tour_own hE.tree hzt).1).2.2).trans g1, ?_⟩
    rw [hG]; exact (closedTo_moved hG hM).2 g2

end

/-! ## The robots leave for the next ports -/

theorem free_probe {deg : ℕ} {rv : ℕ → ℕ} {o : Reg} {co : List Reg} {q : ℕ}
    (h1 : o.transit = false) (h2 : o.probe ≠ 2) (_ : o.claim = 0) (hw : ∀ b ∈ co, b.walk = false)
    (hl : ∀ b ∈ co, b.role = .lead → b.lab = o.lab → b.cmd = .no ∧ b.probe = 1 ∧ b.off = q)
    (he : ∃ b ∈ co, b.role = .lead ∧ b.lab = o.lab) :
    freeStep deg rv o co 7 =
      startProbe deg rv o ((co.filter fun c => mate o c && decide (c.id < o.id)).length + 1 + q) := by
  unfold freeStep
  rw [ite_eq_right (by simp [h1]), ite_eq_right (by simp [h2])]
  rw [show (if ((7 : ℕ) == 1) = true then co.find? fun b => b.walk && b.mode == .t2end && b.fini
      else none) = none from rfl]
  dsimp only
  cases hf : co.find? fun b => (b.role == .lead && b.lab == o.lab) || (b.walk && b.carry) with
  | none =>
    obtain ⟨b, h4, h5, h6⟩ := he
    rw [List.find?_eq_none] at hf
    exact absurd (by simp [h5, h6]) (hf b h4)
  | some b =>
    have h4 := List.find?_some hf
    have h5 := List.mem_of_find?_eq_some hf
    simp only [hw b h5, Bool.false_and, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at h4
    obtain ⟨h6, h7, h8⟩ := hl b h5 h4.1 h4.2
    dsimp only
    rw [ite_eq_right (by simp [hw b h5])]
    unfold follow
    simp [h6, h7, h8]

/-- An unsettled robot whose leader gives it nothing to do. -/
theorem free_idle {deg : ℕ} {rv : ℕ → ℕ} {o : Reg} {co : List Reg} {r : ℕ}
    (h1 : o.transit = false) (h2 : o.probe ≠ 2) (_ : o.claim = 0) (hw : ∀ b ∈ co, b.walk = false)
    (hl : ∀ b ∈ co, b.role = .lead → b.lab = o.lab →
      b.cmd = .no ∧ b.probe ≠ 1 ∧ b.claim = 0 ∧ b.mv = none) :
    freeStep deg rv o co r = (o, none) := by
  unfold freeStep
  rw [ite_eq_right (by simp [h1]), ite_eq_right (by simp [h2])]
  have h4 : (if (r == 1) = true then co.find? fun b => b.walk && b.mode == .t2end && b.fini
      else none) = none := by
    split
    · rw [List.find?_eq_none]
      intro b hb h5
      simp [hw b hb] at h5
    · rfl
  rw [h4]
  dsimp only
  cases hf : co.find? fun b => (b.role == .lead && b.lab == o.lab) || (b.walk && b.carry) with
  | none => rfl
  | some b =>
    have h4 := List.find?_some hf
    have h5 := List.mem_of_find?_eq_some hf
    simp only [hw b h5, Bool.false_and, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at h4
    obtain ⟨h6, h7, h8, h9⟩ := hl b h5 h4.1 h4.2
    dsimp only
    rw [ite_eq_right (by simp [hw b h5])]
    unfold follow
    simp [h6, h7, h8, h9]

open Classical in
/-- The number of unsettled robots of the tree with a smaller identifier. -/
noncomputable def rankOf (S : Snap n D k) (ld i : Fin k) : ℕ :=
  (Finset.univ.filter fun j => Mate S ld j ∧ (S.reg j).id < (S.reg i).id).card

/-- Ranks in a finite set count it. -/
theorem rank_unique {α : Type} [DecidableEq α] (M : Finset α) (f : α → ℕ) (hf : ∀ i j, f i = f j → i = j) :
    ∀ m < M.card, ∃! i, i ∈ M ∧ (M.filter fun j => f j < f i).card = m := by
  have hlt : ∀ i ∈ M, ∀ j ∈ M, f i < f j →
      (M.filter fun x => f x < f i).card < (M.filter fun x => f x < f j).card := by
    intro i hi j _ h
    refine Finset.card_lt_card ⟨fun x hx => ?_, fun g => ?_⟩
    · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
    · have := g (Finset.mem_filter.2 ⟨hi, h⟩)
      simp at this
  have hinj : ∀ i ∈ M, ∀ j ∈ M, (M.filter fun x => f x < f i).card = (M.filter fun x => f x < f j).card →
      i = j := by
    intro i hi j hj h
    rcases lt_trichotomy (f i) (f j) with g | g | g
    · have := hlt i hi j hj g; omega
    · exact hf i j g
    · have := hlt j hj i hi g; omega
  have himg : M.image (fun i => (M.filter fun x => f x < f i).card) = Finset.range M.card := by
    refine Finset.eq_of_subset_of_card_le (fun m hm => ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hm
      refine Finset.mem_range.2 (Finset.card_lt_card ⟨Finset.filter_subset _ _, fun g => ?_⟩)
      have := g hi
      simp at this
    · rw [Finset.card_range, Finset.card_image_of_injOn fun i hi j hj => hinj i hi j hj]
  intro m hm
  obtain ⟨i, hi, h⟩ := Finset.mem_image.1 (himg ▸ Finset.mem_range.2 hm)
  exact ⟨i, ⟨hi, h⟩, fun j hj => hinj j hj.1 i hi (hj.2.trans h.symm)⟩

theorem startProbe_lt {deg p : ℕ} {rv : ℕ → ℕ} {a : Reg} (h : p < deg) : startProbe deg rv a p =
    ({ a with res := 0, probe := 2, resp := some p, retp := some (rv p) }, some p) := by
  unfold startProbe; rw [ite_eq_left h]

theorem startProbe_ge {deg p : ℕ} {rv : ℕ → ℕ} {a : Reg} (h : ¬ p < deg) : startProbe deg rv a p =
    ({ a with res := 0, probe := 3, resp := none }, none) := by
  unfold startProbe; rw [ite_eq_right h]

section
variable {sn : ℕ → Snap n D k} {N T₀ j : ℕ} {ld : Fin k} {b : Fin n} {w r : Site k} {τ : Kids (Site k)}
  {pre post : List (Visit (Site k))} {v : Visit (Site k)} {L : Reg}

/-- **The next batch**: the leader and its robots leave for the ports from `L.off` on. -/
theorem batch_next (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ ((sn 0).reg ld).lab ld b)
    (hl : L.lab = ((sn 0).reg ld).lab) (hE : Exp (sn 0) L b w r τ pre v post) (hL : Free L)
    (hp : L.probe = 1) (hsc : L.scan ≤ 1) (hadd : L.added < L.quota) (hlt : L.t < L.s)
    (hsm : L.s < 2 * N) (hv : v.came = none) (hvf : L.vf = (siteRec (sn 0) w).kid)
    (hoff : L.off < (sn 0).G.degree b) (hcl : ClosedTo (sn 0) L.lab b L.off)
    (h7 : St (sn 0) (sn 7) ((sn 0).reg ld).lab ld (sn 0).reg (sn 0).pos b (T₀ + 7) 7 L) :
    TreeNext (sn 0) (sn 8) N (j + 1) ld := by
  have h1 := hsn.lo
  have h2 := hsn.hi
  have h3 := hsn.div
  have hg := hsn.goods 7 (by omega)
  have hr' : (T₀ + 7) % 8 = 7 := by omega
  have hR := hsn.round 7 (by omega)
  have hG7 := hsn.graph 7 (by omega)
  have hG := hsn.graph 8 le_rfl
  have hA := (treeAt_of_ok h)
  have hrole7 : (sn 7).role ld = .lead := by unfold Snap.role; rw [h7.reg]; exact hL.role
  have hS7 : Still (sn 7) ((sn 0).reg ld).lab (· = ld) 7 := by
    intro i hi _ _
    subst hi
    refine ⟨?_, fun h4 => by rw [hrole7] at h4; cases h4⟩
    rw [h7.reg]; exact Or.inl hL.cmd
  have hlead7 : ∀ i, (sn 7).role i = .lead → ((sn 7).reg i).lab = ((sn 0).reg ld).lab → i = ld := by
    intro i g1 g2
    by_contra g
    exact h7.mid.not_lead i g g1 g2
  -- the leader
  have hlead : (sn 8).reg ld = { L with
      cmd := .no, got := false, res := 0, probe := 2, resp := some L.off,
      retp := some (revN ((sn 0).G.rev b) L.off), T := T₀ + 8 } ∧ (sn 8).pos ld = goTo (sn 0) b (some L.off) := by
    obtain ⟨co, hco, hreg, hpos⟩ := hR.step ld
    unfold outOf at hreg hpos
    have e : leader ((sn 0).G.degree b) (revN ((sn 0).G.rev b)) { L with T := T₀ + 7 } co 7 =
        startProbe ((sn 0).G.degree b) (revN ((sn 0).G.rev b))
          { L with
            T := T₀ + 7, cmd := .no, got := false } L.off := by
      unfold leader
      rw [ite_eq_right (by simp [hp]), ite_eq_left (by rfl), ite_eq_left (by simp [hp])]
    rw [core_lead ((hg ld).lead hrole7) (by omega) (by omega), hr', h7.reg, h7.pos, hG7, e,
      startProbe_lt hoff] at hreg hpos
    exact ⟨hreg, by rw [hpos, goTo_congr hG7]⟩
  -- the others
  have hfree : ∀ i, Mate (sn 0) ld i → let m := L.off + rankOf (sn 0) ld i + 1;
      (sn 8).reg i = { (startProbe ((sn 0).G.degree b) (revN ((sn 0).G.rev b)) ((sn 0).reg i) m).1 with
        T := T₀ + 8 } ∧
      (sn 8).pos i = goTo (sn 0) b
        (startProbe ((sn 0).G.degree b) (revN ((sn 0).G.rev b)) ((sn 0).reg i) m).2 := by
    intro i hi
    dsimp only
    obtain ⟨g1, g2⟩ := (mate_def hA i).1 hi
    have hne : i ≠ ld := by intro g; rw [g, h.lead] at g1; cases g1
    obtain ⟨g3, g4⟩ := h7.mid.free i hne g1 g2
    obtain ⟨-, g6, g7⟩ := h.resting i hi
    have g5 := (h.rest i (by rw [g1]; decide)).2.2.1
    have g8 : (sn 0).pos i = b := h.free_pos i g1 g2
    obtain ⟨co, hco, hreg, hpos⟩ := hR.step i
    have hc := hco.good hg
    unfold outOf at hreg hpos
    have hfr : ((sn 7).reg i).role = .free := by rw [g3]; exact g1
    have e := free_probe (deg := (sn 0).G.degree b) (rv := revN ((sn 0).G.rev b))
      (o := { (sn 0).reg i with T := T₀ + 7 }) (co := co) (q := L.off) g5 g6 g7
      (fun b hb => (good_cmd (hc b hb)).2) (by
        intro c hc g9 g10
        obtain ⟨j, -, -, rfl⟩ := hco.mem.1 hc
        rw [hlead7 j g9 (g10.trans g2), h7.reg]; exact ⟨hL.cmd, hp, rfl⟩)
      ⟨_, hco.mem.2 ⟨ld, hne.symm, by rw [h7.pos, g4, g8], rfl⟩, hrole7, by
        rw [h7.reg]; exact h7.lab.trans g2.symm⟩
    have e2 : (co.filter fun c => mate { (sn 0).reg i with T := T₀ + 7 } c &&
        decide (c.id < ({ (sn 0).reg i with T := T₀ + 7 } : Reg).id)).length = rankOf (sn 0) ld i := by
      rw [co_count hco]
      unfold rankOf
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq, mate,
        beq_iff_eq]
      constructor
      · rintro ⟨⟨q1, q2⟩, ⟨⟨q3, q4⟩, q5⟩, q6⟩
        have q4 : ((sn 7).reg j).lab = ((sn 0).reg ld).lab := q4.trans g2
        have hj : j ≠ ld := by
          intro g; rw [g] at q3; exact absurd (hrole7.symm.trans q3) (by decide)
        obtain ⟨q7, q8⟩ := h7.mid.of_free j hj q3 q4
        rw [(h7.mid.free j hj q7 q8).1] at q6
        exact ⟨(mate_def hA j).2 ⟨q7, q8⟩, q6⟩
      · rintro ⟨q1, q2⟩
        obtain ⟨q3, q4⟩ := (mate_def hA j).1 q1
        have hj : j ≠ ld := by intro g; rw [g, h.lead] at q3; cases q3
        obtain ⟨q5, q6⟩ := h7.mid.free j hj q3 q4
        refine ⟨⟨fun g => by rw [g] at q2; omega, ?_⟩, ?_⟩
        · rw [q6, g4, g8]; exact h.free_pos j q3 q4
        · rw [q5]
          refine ⟨⟨⟨q3, q4.trans g2.symm⟩, ?_⟩, q2⟩
          have := (h.rest j (by rw [q3]; decide)).2.2.1
          simp [this]
    rw [e2, show rankOf (sn 0) ld i + 1 + L.off = L.off + rankOf (sn 0) ld i + 1 by omega] at e
    rw [core_free ((hg i).free hfr) hc (by omega) (by omega), hr', g3, g4, g8, hG7, e] at hreg hpos
    by_cases hm : L.off + rankOf (sn 0) ld i + 1 < (sn 0).G.degree b
    · rw [startProbe_lt hm] at hreg hpos ⊢
      exact ⟨hreg, by rw [hpos, goTo_congr hG7]⟩
    · rw [startProbe_ge hm] at hreg hpos ⊢
      exact ⟨hreg, by rw [hpos, goTo_congr hG7]⟩
  have hfq : ∀ (deg : ℕ) (rv : ℕ → ℕ) (a : Reg) m, Quiet a → a.role = .free →
      Quiet { (startProbe deg rv a m).1 with T := T₀ + 8 } ∧ (startProbe deg rv a m).1.role = .free ∧
        (startProbe deg rv a m).1.claim = a.claim := by
    intro deg rv a m g1 g2
    by_cases hm : m < deg
    · rw [startProbe_lt hm]; exact ⟨g1, g2, rfl⟩
    · rw [startProbe_ge hm]; exact ⟨g1, g2, rfl⟩
  have hS : Still8 (sn 0) (sn 8) ((sn 0).reg ld).lab ld (T₀ + 8) := by
    refine ⟨fun i g1 g2 => ?_, fun i g1 g2 => ?_, ?_, fun i g1 g2 g3 => ?_, fun i => (slot_hist hsn 8 le_rfl i).2.2.1⟩
    · have hne : i ≠ ld := by intro g; rw [g, h.lead] at g1; cases g1
      obtain ⟨g3, g4⟩ := mid_stl hR hG7 hg (by omega) (by omega) hr' h7.mid h.cast hS7 i hne g1 g2
      rw [ite_eq_left rfl, endReg_plain (h.home i g1).2.2] at g3
      exact ⟨g3, g4.trans (h.ways.home i hne g1 g2)⟩
    · have g3 := (hfree i ((mate_def hA i).2 ⟨g1, g2⟩)).1
      have g4 := h.rest i (by rw [g1]; decide)
      have g5 := h.rest2 i (by rw [g1]; decide)
      obtain ⟨g6, g7, -⟩ := hfq ((sn 0).G.degree b) (revN ((sn 0).G.rev b)) ((sn 0).reg i)
        (L.off + rankOf (sn 0) ld i + 1) ⟨g4.2.2.1, g5.1, g4.2.2.2.2, g5.2⟩ g1
      unfold Snap.role
      rw [g3]; exact ⟨g7, g6⟩
    · unfold Snap.role; rw [hlead.1]; exact ⟨hL.role, hL.transit, hL.mv, rfl, rfl⟩
    · have hne : i ≠ ld := by intro g; rw [g, h.lead] at g1; cases g1
      obtain ⟨-, g5⟩ := mid_back hR hg (by omega) (by omega) h7.mid (fun m hm _ _ => by
        subst hm; rw [h7.reg]; change L.cmd ≠ _; rw [hL.cmd]; decide) i hne g2 g3
      unfold Snap.role at g1
      rw [g1] at g5; rcases g5 with g5 | g5 <;> cases g5
  have hrole8 := hlead.1
  refine hS.next hA hG (by rw [hlead.1]; exact hL.ok) fun hF => ?_
  obtain ⟨u₀, hu₀⟩ := hop_valid hoff
  refine probing_inv hS hA hG hl hE hlt hsm hadd hv hoff hsc hcl hF
    (by rw [hlead.1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hL.claim⟩) ?_ ?_
  · rw [ite_eq_left (by rw [hlead.1]), hlead.1, hlead.2, goTo_hop hu₀]
    exact ⟨_, rfl, by rw [hop_congr hG]; exact hop_rev hu₀⟩
  have hM := hS.mate_iff hA
  have hcard : (Finset.univ.filter fun i => mate ((sn 8).reg ld) ((sn 8).reg i) = true).card =
      (Finset.univ.filter fun i => mate ((sn 0).reg ld) ((sn 0).reg i) = true).card := by
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hM i
  have eo : ((sn 8).reg ld).off = L.off := by rw [hlead.1]
  have er : ((sn 8).reg ld).resp = some L.off := by rw [hlead.1]
  have ep : ((sn 8).reg ld).probe = 2 := by rw [hlead.1]
  have hresp : ∀ i, Mate (sn 0) ld i → ∀ p, ((sn 8).reg i).resp = some p ↔
      p = L.off + rankOf (sn 0) ld i + 1 ∧ p < (sn 0).G.degree b := by
    intro i hi p
    rw [(hfree i hi).1]
    by_cases hm : L.off + rankOf (sn 0) ld i + 1 < (sn 0).G.degree b
    · rw [startProbe_lt hm]
      change some _ = some p ↔ _
      rw [Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨rfl, hm⟩
      · rintro ⟨rfl, -⟩; rfl
    · rw [startProbe_ge hm]
      change none = some p ↔ _
      constructor
      · intro g; cases g
      · rintro ⟨rfl, g⟩; exact absurd g hm
  unfold ProbeInv
  dsimp only
  rw [ep, eo, hcard, hG]
  refine ⟨Or.inl rfl, ?_, fun i hi => ?_, fun p g1 g2 g3 => ?_, fun i hi => ?_⟩
  · rw [show ((sn 8).reg ld).vf = L.vf by rw [hlead.1], hvf]
    exact congrArg NodeRec.kid ((hS.moved hA hG).own w (by rw [← hl]; exact hE.site)).2.1.symm
  · have hi := (hM i).1 hi
    rw [(hfree i hi).1]
    exact ((hfq _ _ _ _ ⟨(h.rest i (by rw [((mate_def hA i).1 hi).1]; decide)).2.2.1,
      (h.rest2 i (by rw [((mate_def hA i).1 hi).1]; decide)).1,
      (h.rest i (by rw [((mate_def hA i).1 hi).1]; decide)).2.2.2.2,
      (h.rest2 i (by rw [((mate_def hA i).1 hi).1]; decide)).2⟩ ((mate_def hA i).1 hi).1).2.2).trans
      (h.resting i hi).2.2
  · by_cases hpo : p = L.off
    · refine ⟨ld, ⟨Or.inl rfl, by rw [er, hpo]⟩, fun i hi => ?_⟩
      rcases hi.1 with g | g
      · exact g
      · have := ((hresp i ((hM i).1 g) p).1 hi.2).1; omega
    · obtain ⟨i, ⟨g4, g5⟩, g6⟩ := rank_unique
        (Finset.univ.filter fun i => mate ((sn 0).reg ld) ((sn 0).reg i) = true) (fun i => ((sn 0).reg i).id)
        (fun i j => h.ids i j) (p - L.off - 1) (by omega)
      have hrk : ∀ i, ((Finset.univ.filter fun i => mate ((sn 0).reg ld) ((sn 0).reg i) = true).filter
          fun j => ((sn 0).reg j).id < ((sn 0).reg i).id).card = rankOf (sn 0) ld i := by
        intro i; unfold rankOf; rw [Finset.filter_filter]; congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
      rw [hrk] at g5
      have hi0 : Mate (sn 0) ld i := (Finset.mem_filter.1 g4).2
      refine ⟨i, ⟨Or.inr ((hM i).2 hi0), (hresp i hi0 p).2 ⟨by omega, g2⟩⟩, fun i' hi' => ?_⟩
      rcases hi'.1 with g | g
      · rw [g, er] at hi'
        exact absurd (Option.some.inj hi'.2).symm hpo
      · have g7 := (hM i').1 g
        have g8 := ((hresp i' g7 p).1 hi'.2).1
        exact g6 i' ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, g7⟩, by rw [hrk]; omega⟩
  · rcases hi with rfl | hi
    · refine Or.inr ⟨L.off, u₀, er, le_rfl, hoff, by rw [hop_congr hG]; exact hu₀, by rw [hlead.1], ep,
        fun _ => by rw [hlead.2]; exact goTo_hop hu₀, fun g => by omega⟩
    · have hi0 := (hM i).1 hi
      obtain ⟨g1, g2⟩ := hfree i hi0
      by_cases hm : L.off + rankOf (sn 0) ld i + 1 < (sn 0).G.degree b
      · rw [startProbe_lt hm] at g1 g2
        obtain ⟨u, hu⟩ := hop_valid hm
        refine Or.inr ⟨_, u, by rw [g1], by omega, hm, by rw [hop_congr hG]; exact hu, by rw [g1], by rw [g1],
          fun _ => by rw [g2]; exact goTo_hop hu, fun g => by omega⟩
      · rw [startProbe_ge hm] at g1 g2
        exact Or.inl ⟨by rw [g1], by rw [g1], g2⟩

end

end

section
/-! ## The probers come back -/

theorem look_le (o : Reg) (co : List Reg) : look o co ≤ 3 := by
  unfold look
  induction co with
  | nil => simp
  | cons b co ih =>
    simp only [List.map_cons, List.foldr_cons]
    refine max_le ?_ ih
    split
    · omega
    · split
      · split <;> omega
      · omega

theorem holder_role {b : Reg} (h : holder b = true) : b.role = .stl := by
  unfold holder at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1

/-- A prober sees a holder of a node iff `look` is at least 2. -/
theorem look_two (o : Reg) (co : List Reg) : 2 ≤ look o co ↔ ∃ b ∈ co, holder b = true := by
  unfold look
  induction co with
  | nil => simp
  | cons b co ih =>
    simp only [List.map_cons, List.foldr_cons, le_max_iff, ih, List.mem_cons, exists_eq_or_imp]
    refine or_congr ?_ Iff.rfl
    by_cases h : holder b = true
    · have := holder_role h
      simp only [this, h, ite_true, iff_true]
      simp only [show ((Role.stl == Role.neu) = false) from rfl, Bool.false_eq_true, ite_false]
      split <;> omega
    · simp only [h, iff_false]
      split <;> simp

/-- It sees a holder of another tree iff `look` is 3. -/
theorem look_three (o : Reg) (co : List Reg) :
    3 ≤ look o co ↔ ∃ b ∈ co, holder b = true ∧ b.lab ≠ o.lab := by
  unfold look
  induction co with
  | nil => simp
  | cons b co ih =>
    simp only [List.map_cons, List.foldr_cons, le_max_iff, ih, List.mem_cons, exists_eq_or_imp]
    refine or_congr ?_ Iff.rfl
    by_cases h : holder b = true
    · have := holder_role h
      simp only [this, h, ite_true, true_and]
      simp only [show ((Role.stl == Role.neu) = false) from rfl, Bool.false_eq_true, ite_false]
      by_cases h2 : b.lab = o.lab <;> simp [h2]
    · simp only [h, false_and, iff_false]
      split <;> simp

/-- **Rounds 0 to 4 of the other trees**: a settled robot that a prober of the tree `l` meets in round 4 at
one of its homes stands at a site, seen from the beginning of the slot. -/
def Guests (S S₄ : Snap n D k) (l : ℕ) : Prop :=
  ∀ i, holder (S₄.reg i) = true → (S₄.reg i).lab ≠ l → Foreign S l (S₄.pos i)

/-- **Rounds 0 to 4 of the other trees**: each of their second homes is occupied in round 4. -/
def Hosts (S S₄ : Snap n D k) (l : ℕ) : Prop :=
  ∀ i, IsSite S (i, true) → (S.reg i).lab ≠ l →
    holder (S₄.reg i) = true ∧ (S₄.reg i).lab = (S.reg i).lab ∧ sitePos S (i, true) = some (S₄.pos i)

/-- What a prober has stored before round `r`. -/
def Seen (S S₄ : Snap n D k) (i : Fin k) (r ρ : ℕ) : Prop :=
  (1 ≤ r → r ≤ 4 → ∃ c, CoOf S i c ∧ ρ = look (S.reg i) c) ∧
  (5 ≤ r → ∃ c c', CoOf S i c ∧ CoOf S₄ i c' ∧ ρ = max (look (S.reg i) c) (look (S.reg i) c'))

theorem prober_round {S S₄ : Snap n D k} {i : Fin k} {a : Reg} {co : List Reg} {r T ρ : ℕ} (hr : r < 7)
    (ha : a = { S.reg i with T := T, res := ρ }) (h : Seen S S₄ i r ρ) (h0 : r = 0 → CoOf S i co)
    (h4 : r = 4 → CoOf S₄ i co) :
    ∃ ρ', prober a co r = ({ S.reg i with T := T, res := ρ' }, none) ∧ Seen S S₄ i (r + 1) ρ' := by
  subst ha
  unfold prober
  by_cases hr0 : r = 0
  · subst hr0
    exact ⟨look (S.reg i) co, rfl, fun _ _ => ⟨co, h0 rfl, rfl⟩, fun g => by omega⟩
  · rw [ite_eq_right (by simp [hr0])]
    by_cases hr4 : r = 4
    · subst hr4
      obtain ⟨c, g1, g2⟩ := h.1 (by omega) (by omega)
      exact ⟨max ρ (look (S.reg i) co), rfl, fun _ g => by omega, fun _ => ⟨c, co, g1, h4 rfl, by rw [g2]⟩⟩
    · rw [ite_eq_right (by simp [hr4]), ite_eq_right (by simp; omega)]
      exact ⟨ρ, rfl, fun _ g => h.1 (by omega) (by omega), fun g => h.2 (by omega)⟩

section
variable {sn : ℕ → Snap n D k} {N T₀ j : ℕ} {ld : Fin k} {b : Fin n} {w r : Site k} {τ : Kids (Site k)}
  {pre post : List (Visit (Site k))} {v : Visit (Site k)} {l : ℕ}

/-- The state of the tree before round `r` of a slot in which the robots probe. -/
structure Away (sn : ℕ → Snap n D k) (T₀ l : ℕ) (ld : Fin k) (r : ℕ) : Prop where
  mid : Mid (sn 0) (sn r) l (fun i => i = ld ∨ Mate (sn 0) ld i) (sn 0).reg (sn 0).pos (T₀ + r) r
  out : ∀ i, i = ld ∨ Mate (sn 0) ld i → (sn r).pos i = (sn 0).pos i ∧
    ∃ ρ, (sn r).reg i = { (sn 0).reg i with T := T₀ + r, res := ρ } ∧
      (((sn 0).reg i).probe = 2 → Seen (sn 0) (sn 4) i r ρ)

theorem away_lead (hA : TreeAt (sn 0) N T₀ l ld) (hsn : SlotRun sn N T₀) {r : ℕ} (hr : r ≤ 8)
    (i : Fin k) (h1 : (sn r).role i = .lead) (h2 : ((sn r).reg i).lab = l) : i = ld := by
  obtain ⟨-, g1, g2, -⟩ := slot_hist hsn r hr i
  have g3 := g1 h1
  exact hA.only i g3 ((g2 (by rw [g3]; decide)).2.symm.trans h2)

theorem away_cast (hA : TreeAt (sn 0) N T₀ l ld) :
    Cast N l (fun i => i = ld ∨ Mate (sn 0) ld i) (sn 0).reg := by
  refine ⟨fun i _ h2 h3 => ?_, fun i h1 h2 h3 => absurd (Or.inr ((mate_def hA i).2 ⟨h2, h3⟩)) h1⟩
  obtain ⟨h4, h5, h6, h7, h8⟩ := hA.rest i (by unfold Snap.role; rw [h2]; decide)
  obtain ⟨h9, h10, h11⟩ := hA.home i h2
  refine ⟨h2, h7, h9, h8, ?_, fun h12 => ?_, h4⟩
  · split
    · rfl
    · rename_i h12; rw [h11, ite_eq_right h12]
  · left; rw [h11, ite_eq_left h12]

theorem away_zero (hA : TreeAt (sn 0) N T₀ l ld) : Away sn T₀ l ld 0 := by
  have hT : ∀ i, (sn 0).role i ≠ .neu → ((sn 0).reg i).T = T₀ := fun i h => (hA.rest i h).2.1
  have hX : ∀ i, i = ld ∨ Mate (sn 0) ld i → (sn 0).role i ≠ .neu := by
    rintro i (rfl | h)
    · rw [hA.lead]; decide
    · rw [((mate_def hA i).1 h).1]; decide
  refine ⟨⟨fun i _ h2 h3 => ⟨?_, ?_⟩, fun i h1 h2 h3 => ?_, fun i h1 h2 h3 => ⟨h3, ?_⟩⟩, fun i hi => ⟨rfl, ((sn 0).reg i).res, ?_,
    fun _ => ⟨fun g => by omega, fun g => by omega⟩⟩⟩
  · have h4 := hT i (by unfold Snap.role; rw [h2]; decide)
    have h5 := (hA.home i h2).1
    unfold midReg hereAt
    generalize (sn 0).reg i = a at h4 h5
    cases a
    simp only at h4 h5
    subst h4; subst h5
    simp
  · unfold midPos; split <;> rfl
  · exact absurd (Or.inr ((mate_def hA i).2 ⟨h2, h3⟩)) h1
  · cases h4 : ((sn 0).reg i).role with
    | neu => exact absurd h4 h2
    | stl => exact Or.inl rfl
    | free => exact Or.inr rfl
    | lead => exact absurd (Or.inl (hA.only i h4 h3)) h1
  · exact withT (hT i (hX i hi))

/-- The robots of the tree that are not settled give no command. -/
theorem away_still (hA : TreeAt (sn 0) N T₀ l ld) {r : ℕ} (h : Away sn T₀ l ld r) :
    Still (sn r) l (fun i => i = ld ∨ Mate (sn 0) ld i) r := by
  intro i hi _ _
  obtain ⟨-, ρ, g1, -⟩ := h.out i hi
  have g2 : (sn 0).role i = .lead ∨ (sn 0).role i = .free := by
    rcases hi with rfl | hi
    · exact Or.inl hA.lead
    · exact Or.inr ((mate_def hA i).1 hi).1
  have g3 := hA.rest i (by rcases g2 with g | g <;> rw [g] <;> decide)
  unfold Snap.role
  rw [g1]
  refine ⟨Or.inl g3.2.2.2.2, fun g4 => ?_⟩
  have g4 : (sn 0).role i = .stl := g4
  rw [g4] at g2; rcases g2 with g | g <;> cases g

/-- What the leader and the waiting robots do in a round, `r ≤ 7`. -/
theorem away_core (hsn : SlotRun sn N T₀) (hA : TreeAt (sn 0) N T₀ l ld)
    (hld : ((sn 0).reg ld).probe = 2) (hcl : ((sn 0).reg ld).claim = 0)
    (hma : ∀ i, Mate (sn 0) ld i → ((sn 0).reg i).claim = 0) {r : ℕ} (hr : r < 8) (h : Away sn T₀ l ld r)
    (i : Fin k) (hi : i = ld ∨ Mate (sn 0) ld i) {co : List Reg} (hco : CoOf (sn r) i co) (deg : ℕ)
    (rv : ℕ → ℕ) : core deg rv ((sn r).reg i) co =
      (if ((sn 0).reg i).probe = 2 then
        ({ (prober ((sn r).reg i) co r).1 with T := T₀ + r + 1 }, (prober ((sn r).reg i) co r).2)
      else ({ (sn r).reg i with T := T₀ + r + 1 }, none)) := by
  have a1 := hsn.lo
  have a2 := hsn.hi
  have a3 := hsn.div
  have hr' : (T₀ + r) % 8 = r := by omega
  have hg := hsn.goods r (by omega)
  have hc := hco.good hg
  obtain ⟨-, ρ, g1, -⟩ := h.out i hi
  rcases hi with rfl | hi
  · have hro : ((sn r).reg i).role = .lead := by rw [g1]; exact hA.lead
    rw [ite_eq_left hld, core_lead ((hg i).lead hro) (by omega) (by omega), hr']
    unfold leader
    rw [ite_eq_left (by rw [g1]; simp [hld])]
  · obtain ⟨g2, g3⟩ := (mate_def hA i).1 hi
    have g4 := hA.rest i (by rw [g2]; decide)
    have hro : ((sn r).reg i).role = .free := by rw [g1]; exact g2
    rw [core_free ((hg i).free hro) hc (by omega) (by omega), hr']
    by_cases hp : ((sn 0).reg i).probe = 2
    · rw [ite_eq_left hp]
      unfold freeStep
      rw [ite_eq_right (by rw [g1]; simp [g4.2.2.1]), ite_eq_left (by rw [g1]; simp [hp])]
    · rw [ite_eq_right hp, free_idle (by rw [g1]; exact g4.2.2.1) (by rw [g1]; exact hp)
        (by rw [g1]; exact hma i hi) (fun b hb => (good_cmd (hc b hb)).2)]
      intro c hc' q1 q2
      obtain ⟨m, -, -, rfl⟩ := hco.mem.1 hc'
      have q3 : m = ld := away_lead hA hsn (by omega) m q1 (q2.trans (by rw [g1]; exact g3))
      obtain ⟨-, ρ', q4, -⟩ := h.out m (Or.inl q3)
      have q5 := hA.rest ld (by rw [hA.lead]; decide)
      have q6 := hA.rest2 ld (by rw [hA.lead]; decide)
      rw [q4, q3]
      exact ⟨q5.2.2.2.2, by change ((sn 0).reg ld).probe ≠ 1; omega, hcl, q6.1⟩

theorem away_step (hsn : SlotRun sn N T₀) (hA : TreeAt (sn 0) N T₀ l ld)
    (hld : ((sn 0).reg ld).probe = 2) (hcl : ((sn 0).reg ld).claim = 0)
    (hma : ∀ i, Mate (sn 0) ld i → ((sn 0).reg i).claim = 0) {r : ℕ} (hr : r < 7) (h : Away sn T₀ l ld r) :
    Away sn T₀ l ld (r + 1) := by
  have a1 := hsn.lo
  have a2 := hsn.hi
  have a3 := hsn.div
  refine ⟨mid_step (T := T₀ + r) (hsn.round r (by omega)) (hsn.graph r (by omega)) (hsn.goods r (by omega))
    (by omega) (by omega) (by omega) hr h.mid (away_cast hA) (away_still hA h), fun i hi => ?_⟩
  obtain ⟨co, hco, hreg, hpos⟩ := (hsn.round r (by omega)).step i
  obtain ⟨g1, ρ, g2, g3⟩ := h.out i hi
  unfold outOf at hreg hpos
  rw [away_core hsn hA hld hcl hma (by omega) h i hi hco] at hreg hpos
  by_cases hp : ((sn 0).reg i).probe = 2
  · rw [ite_eq_left hp] at hreg hpos
    obtain ⟨ρ', g4, g5⟩ := prober_round (co := co) hr g2 (g3 hp) (fun g => by subst g; exact hco)
      (fun g => by subst g; exact hco)
    rw [g4] at hreg hpos
    exact ⟨hpos.trans g1, ρ', by rw [hreg, g2]; rfl, fun _ => g5⟩
  · rw [ite_eq_right hp] at hreg hpos
    exact ⟨hpos.trans g1, ρ, by rw [hreg, g2]; rfl, fun g => absurd g hp⟩

/-- **The probers are back**: each knows whether its node is own, foreign or neither. -/
theorem back_next (hsn : SlotRun sn N T₀) (hA : TreeAt (sn 0) N T₀ ((sn 0).reg ld).lab ld)
    (hok : ((sn 0).reg ld).ok = 0) (hE : Exp (sn 0) ((sn 0).reg ld) b w r τ pre v post)
    (hld : ((sn 0).reg ld).probe = 2) (hcl0 : ((sn 0).reg ld).claim = 0) (hsc : ((sn 0).reg ld).scan ≤ 1)
    (hadd : ((sn 0).reg ld).added < ((sn 0).reg ld).quota) (hlt : ((sn 0).reg ld).t < ((sn 0).reg ld).s)
    (hsm : ((sn 0).reg ld).s < 2 * N) (hv : v.came = none)
    (hoff : ((sn 0).reg ld).off < (sn 0).G.degree b)
    (hcl : ClosedTo (sn 0) ((sn 0).reg ld).lab b ((sn 0).reg ld).off) (hP : ProbeInv (sn 0) ld b w)
    (hGu : Guests (sn 0) (sn 4) ((sn 0).reg ld).lab) (hHo : Hosts (sn 0) (sn 4) ((sn 0).reg ld).lab) :
    TreeNext (sn 0) (sn 8) N (j + 1) ld := by
  have a1 := hsn.lo
  have a2 := hsn.hi
  have a3 := hsn.div
  have hG := hsn.graph 8 le_rfl
  have hG7 := hsn.graph 7 (by omega)
  unfold ProbeInv at hP
  dsimp only at hP
  obtain ⟨-, hvf, hma, huni, hall⟩ := hP
  have st : ∀ r ≤ 7, Away sn T₀ ((sn 0).reg ld).lab ld r := by
    intro r
    induction r with
    | zero => exact fun _ => away_zero hA
    | succ r ih => exact fun hr => away_step hsn hA hld hcl0 hma (by omega) (ih (by omega))
  have h7 := st 7 le_rfl
  have hR := hsn.round 7 (by omega)
  have hg := hsn.goods 7 (by omega)
  -- what a robot that is not settled does in round 7
  have hout : ∀ i, i = ld ∨ Mate (sn 0) ld i → ∃ ρ, (((sn 0).reg i).probe = 2 → Seen (sn 0) (sn 4) i 7 ρ) ∧
      (sn 8).reg i = { (sn 0).reg i with
        T := T₀ + 8, res := ρ, probe := if ((sn 0).reg i).probe = 2 then 3 else ((sn 0).reg i).probe } ∧
      (sn 8).pos i = if ((sn 0).reg i).probe = 2 then goTo (sn 0) ((sn 0).pos i) ((sn 0).reg i).retp
        else (sn 0).pos i := by
    intro i hi
    obtain ⟨co, hco, hreg, hpos⟩ := hR.step i
    obtain ⟨g1, ρ, g2, g3⟩ := h7.out i hi
    unfold outOf at hreg hpos
    rw [away_core hsn hA hld hcl0 hma (by omega) h7 i hi hco] at hreg hpos
    refine ⟨ρ, g3, ?_⟩
    by_cases hp : ((sn 0).reg i).probe = 2
    · rw [ite_eq_left hp] at hreg hpos
      have e : prober ((sn 7).reg i) co 7 = ({ (sn 7).reg i with probe := 3 }, ((sn 7).reg i).retp) := rfl
      rw [e, g2] at hreg hpos
      rw [ite_eq_left hp, ite_eq_left hp]
      exact ⟨hreg, by rw [hpos, g1, goTo_congr hG7]⟩
    · rw [ite_eq_right hp, g2] at hreg hpos
      rw [ite_eq_right hp, ite_eq_right hp]
      exact ⟨hreg, hpos.trans g1⟩
  have hXne : ∀ i, i = ld ∨ Mate (sn 0) ld i → (sn 0).role i ≠ .neu ∧ (sn 0).role i ≠ .stl := by
    rintro i (rfl | h)
    · rw [hA.lead]; decide
    · rw [((mate_def hA i).1 h).1]; decide
  have hq : ∀ i, i = ld ∨ Mate (sn 0) ld i → (sn 8).role i = (sn 0).role i ∧ Quiet ((sn 8).reg i) := by
    intro i hi
    obtain ⟨ρ, -, g1, -⟩ := hout i hi
    have g2 := hA.rest i (hXne i hi).1
    have g3 := hA.rest2 i (hXne i hi).1
    unfold Snap.role
    rw [g1]; exact ⟨rfl, g2.2.2.1, g3.1, g2.2.2.2.2, g3.2⟩
  have hS : Still8 (sn 0) (sn 8) ((sn 0).reg ld).lab ld (T₀ + 8) := by
    refine ⟨fun i g1 g2 => ?_, fun i g1 g2 => ?_, ?_, fun i g1 g2 g3 => ?_, fun i => (slot_hist hsn 8 le_rfl i).2.2.1⟩
    · have hne : ¬ (i = ld ∨ Mate (sn 0) ld i) := fun g => (hXne i g).2 g1
      obtain ⟨g3, g4⟩ := mid_stl hR hG7 hg (by omega) (by omega) (by omega) h7.mid (away_cast hA)
        (away_still hA h7) i hne g1 g2
      rw [ite_eq_left rfl, endReg_plain (hA.home i g1).2.2] at g3
      refine ⟨g3, g4.trans ?_⟩
      unfold midPos
      split
      · rename_i h4
        obtain ⟨u, h6, h7⟩ := hA.paths i ⟨g1, fun _ => h4⟩
        exact tripPos_back (hA.home i g1).2.1 (tripPos_out (hA.home i g1).2.1 h6).2 h7
      · rfl
    · have := hq i (Or.inr ((mate_def hA i).2 ⟨g1, g2⟩)); exact ⟨this.1.trans g1, this.2⟩
    · have := hq ld (Or.inl rfl); exact ⟨this.1.trans hA.lead, this.2⟩
    · have hne : ¬ (i = ld ∨ Mate (sn 0) ld i) := fun g => (hXne i g).1 g1
      obtain ⟨-, g5⟩ := mid_back hR hg (by omega) (by omega) h7.mid (fun m hm q1 q2 q3 => by
        rcases (away_still hA h7 m hm (by rw [q1]; decide) q2).1 with g | g
        · rw [g] at q3; cases q3
        · rw [g.1] at q3; cases q3) i hne g2 g3
      unfold Snap.role at g1
      rw [g1] at g5; rcases g5 with g5 | g5 <;> cases g5
  obtain ⟨ρl, -, hl1, hl2⟩ := hout ld (Or.inl rfl)
  rw [ite_eq_left hld] at hl1 hl2
  -- the node of a prober
  have hback : ∀ i, i = ld ∨ Mate (sn 0) ld i → ((sn 0).reg i).probe = 2 → ∀ p u,
      (sn 0).hop b p = some u → ((sn 0).reg i).retp = some (revN ((sn 0).G.rev b) p) → (sn 0).pos i = u →
      goTo (sn 0) ((sn 0).pos i) ((sn 0).reg i).retp = b := by
    intro i _ _ p u g1 g2 g3
    rw [g2, g3]; exact goTo_hop (hop_rev g1)
  have hsee : ∀ i, i = ld ∨ Mate (sn 0) ld i → ∀ ρ, Seen (sn 0) (sn 4) i 7 ρ →
      (ρ = 2 ∧ Own (sn 0) ((sn 0).reg ld).lab ((sn 0).pos i)) ∨
      (ρ = 3 ∧ Foreign (sn 0) ((sn 0).reg ld).lab ((sn 0).pos i)) ∨
      (ρ ≤ 1 ∧ ¬ Own (sn 0) ((sn 0).reg ld).lab ((sn 0).pos i)) := by
    intro i hi ρ hρ
    obtain ⟨c, c', q1, q2, rfl⟩ := hρ.2 (by omega)
    have hlab : ((sn 0).reg i).lab = ((sn 0).reg ld).lab := by
      rcases hi with rfl | hi
      · rfl
      · exact ((mate_def hA i).1 hi).2
    have hp4 := ((st 4 (by omega)).out i hi).1
    -- holders at the beginning and in round 4
    have k0 : ∀ m, holder ((sn 0).reg m) = true → IsSite (sn 0) (m, false) ∧
        sitePos (sn 0) (m, false) = some ((sn 0).pos m) := fun m g =>
      ⟨⟨holder_role g, fun g => by cases g⟩, rfl⟩
    have o4 : ∀ m, (sn 0).role m = .stl → ((sn 0).reg m).lab = ((sn 0).reg ld).lab →
        (sn 4).reg m = midReg ((sn 0).reg m) (T₀ + 4) 4 ∧
        sitePos (sn 0) (m, ((sn 0).reg m).two) = some ((sn 4).pos m) := by
      intro m g1 g2
      obtain ⟨g3, g4⟩ := (st 4 (by omega)).mid.stl m (fun g => (hXne m g).2 g1) g1 g2
      refine ⟨g3, ?_⟩
      rw [g4]
      unfold midPos
      cases h4 : ((sn 0).reg m).two with
      | false => rfl
      | true =>
        obtain ⟨u, h5, h6⟩ := hA.paths m ⟨g1, fun _ => h4⟩
        rw [h5, ite_eq_left rfl, (tripPos_out (hA.home m g1).2.1 h5).1]
    have h3 := look_le ((sn 0).reg i) c
    have h3' := look_le ((sn 0).reg i) c'
    by_cases f3 : 3 ≤ look ((sn 0).reg i) c ∨ 3 ≤ look ((sn 0).reg i) c'
    · refine Or.inr (Or.inl ⟨by omega, ?_⟩)
      rcases f3 with f | f
      · obtain ⟨x, g1, g2, g3⟩ := (look_three _ _).1 f
        obtain ⟨m, -, g4, rfl⟩ := q1.mem.1 g1
        obtain ⟨g5, g6⟩ := k0 m g2
        exact ⟨(m, false), g5, by rw [← hlab]; exact g3, by rw [g6, g4]⟩
      · obtain ⟨x, g1, g2, g3⟩ := (look_three _ _).1 f
        obtain ⟨m, -, g4, rfl⟩ := q2.mem.1 g1
        have := hGu m g2 (by rw [← hlab]; exact g3)
        rwa [g4, hp4] at this
    · have f3a : ¬ 3 ≤ look ((sn 0).reg i) c := fun g => f3 (Or.inl g)
      have f3b : ¬ 3 ≤ look ((sn 0).reg i) c' := fun g => f3 (Or.inr g)
      by_cases f2 : 2 ≤ look ((sn 0).reg i) c ∨ 2 ≤ look ((sn 0).reg i) c'
      · refine Or.inl ⟨by omega, ?_⟩
        rcases f2 with f | f
        · obtain ⟨x, g1, g2⟩ := (look_two _ _).1 f
          have g3 : x.lab = ((sn 0).reg i).lab := by
            by_contra g; exact f3a ((look_three _ _).2 ⟨x, g1, g2, g⟩)
          obtain ⟨m, -, g4, rfl⟩ := q1.mem.1 g1
          obtain ⟨g5, g6⟩ := k0 m g2
          exact ⟨(m, false), ⟨g5, g3.trans hlab⟩, by rw [g6, g4]⟩
        · obtain ⟨x, g1, g2⟩ := (look_two _ _).1 f
          have g3 : x.lab = ((sn 0).reg i).lab := by
            by_contra g; exact f3b ((look_three _ _).2 ⟨x, g1, g2, g⟩)
          obtain ⟨m, -, g4, rfl⟩ := q2.mem.1 g1
          have g5 : ¬ (m = ld ∨ Mate (sn 0) ld m) := by
            intro g
            obtain ⟨-, ρ', g6, -⟩ := (st 4 (by omega)).out m g
            have g7 := holder_role g2
            rw [g6] at g7
            exact (hXne m g).2 g7
          obtain ⟨g6, g7⟩ := (st 4 (by omega)).mid.of_stl m g5 (holder_role g2) (g3.trans hlab)
          exact ⟨(m, ((sn 0).reg m).two), ⟨⟨g6, fun g => g⟩, g7⟩, by rw [(o4 m g6 g7).2, g4, hp4]⟩
      · refine Or.inr (Or.inr ⟨by omega, ?_⟩)
        rintro ⟨⟨m, e⟩, ⟨g1, g2⟩, g3⟩
        have g0 : (sn 0).role m = .stl := g1.1
        have hne : m ≠ i := fun g => (hXne i hi).2 (g ▸ g0)
        apply f2
        cases e with
        | false =>
          have g4 : (sn 0).pos m = (sn 0).pos i := Option.some.inj g3
          refine Or.inl ((look_two _ _).2 ⟨_, q1.mem.2 ⟨m, hne, g4, rfl⟩, ?_⟩)
          unfold holder
          have g5 := hA.rest m (by rw [g0]; decide)
          have g0 : ((sn 0).reg m).role = .stl := g0
          simp [g0, g5.2.2.2.1, (hA.home m g0).1]
        | true =>
          have g4 : ((sn 0).reg m).two = true := g1.2 rfl
          obtain ⟨g5, g6⟩ := o4 m g0 g2
          rw [g4, g3] at g6
          refine Or.inr ((look_two _ _).2 ⟨_, q2.mem.2 ⟨m, hne, by rw [hp4]; exact (Option.some.inj g6).symm, rfl⟩, ?_⟩)
          rw [g5]
          have g7 := hA.rest m (by rw [g0]; decide)
          have g0 : ((sn 0).reg m).role = .stl := g0
          simp [holder, midReg, hereAt, g4, g0, g7.2.2.2.1]
  refine hS.next hA hG (by rw [hl1]; exact hok) fun hF => ?_
  have hM := hS.mate_iff hA
  have hOwn := (hS.moved hA hG).own_iff
  have hldpos : (sn 8).pos ld = b := by
    rcases hall ld (Or.inl rfl) with ⟨-, g, -⟩ | ⟨p, u, g1, g2, g3, g4, g5, g6, g7, -⟩
    · omega
    · rw [hl2]; exact hback ld (Or.inl rfl) hld p u g4 g5 (g7 hld)
  refine probing_inv hS hA hG rfl hE hlt hsm hadd hv hoff hsc hcl hF
    (by rw [hl1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcl0⟩) ?_ ?_
  · rw [ite_eq_right (by rw [hl1]; change ¬ (3 : ℕ) = 2; decide)]; exact hldpos
  have hcard : (Finset.univ.filter fun i => mate ((sn 8).reg ld) ((sn 8).reg i) = true).card =
      (Finset.univ.filter fun i => mate ((sn 0).reg ld) ((sn 0).reg i) = true).card := by
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hM i
  have eo : ((sn 8).reg ld).off = ((sn 0).reg ld).off := by rw [hl1]
  have ep : ((sn 8).reg ld).probe = 3 := by rw [hl1]
  have el : ((sn 8).reg ld).lab = ((sn 0).reg ld).lab := by rw [hl1]
  have hX : ∀ i, (i = ld ∨ Mate (sn 8) ld i) ↔ (i = ld ∨ Mate (sn 0) ld i) := fun i => or_congr Iff.rfl (hM i)
  have hresp : ∀ i, i = ld ∨ Mate (sn 0) ld i → ((sn 8).reg i).resp = ((sn 0).reg i).resp := by
    intro i hi; obtain ⟨ρ, -, g, -⟩ := hout i hi; rw [g]
  unfold ProbeInv
  dsimp only
  rw [ep, eo, el, hcard, hG]
  refine ⟨Or.inr rfl, ?_, fun i hi => ?_, fun p g1 g2 g3 => ?_, fun i hi => ?_⟩
  · rw [show ((sn 8).reg ld).vf = ((sn 0).reg ld).vf by rw [hl1], hvf]
    exact congrArg NodeRec.kid ((hS.moved hA hG).own w hE.site).2.1.symm
  · have hi := (hM i).1 hi
    obtain ⟨ρ, -, g, -⟩ := hout i (Or.inr hi)
    rw [g]; exact hma i hi
  · obtain ⟨i, ⟨g4, g5⟩, g6⟩ := huni p g1 g2 g3
    refine ⟨i, ⟨(hX i).2 g4, (hresp i g4).trans g5⟩, fun i' hi' => g6 i' ⟨(hX i').1 hi'.1, ?_⟩⟩
    exact (hresp i' ((hX i').1 hi'.1)).symm.trans hi'.2
  · have hi := (hX i).1 hi
    obtain ⟨ρ, q1, q2, q3⟩ := hout i hi
    rcases hall i hi with ⟨g1, g2, g3⟩ | ⟨p, u, g1, g2, g3, g4, g5, g6, g7, -⟩
    · have : ¬ ((sn 0).reg i).probe = 2 := by omega
      rw [ite_eq_right this] at q2 q3
      exact Or.inl ⟨by rw [q2]; exact g1, by rw [q2]; exact g2, q3.trans g3⟩
    · have hp : ((sn 0).reg i).probe = 2 := g6.trans hld
      rw [ite_eq_left hp] at q2 q3
      have hu := g7 hld
      refine Or.inr ⟨p, u, by rw [q2]; exact g1, g2, g3, by rw [hop_congr hG]; exact g4, by rw [q2]; exact g5,
        by rw [q2], fun g => by omega, fun _ => ⟨q3.trans (hback i hi hp p u g4 g5 hu), ?_⟩⟩
      rw [q2, ← hu]
      rcases hsee i hi ρ (q1 hp) with ⟨f1, f2⟩ | ⟨f1, f2⟩ | ⟨f1, f2⟩
      · exact Or.inl ⟨f1, (hOwn _).2 f2⟩
      · exact Or.inr (Or.inl ⟨f1, hF _ f2⟩)
      · exact Or.inr (Or.inr ⟨f1, fun g => f2 ((hOwn _).1 g)⟩)

end

end

section
/-! ## The slots of EXPAND that change no record -/

theorem tourRes_T (a : Reg) (q : Option ℕ) (R : NodeRec) (t : ℕ) :
    ({ tourRes a q R with T := t } : Reg) = tourRes { a with T := t } q R := by
  unfold tourRes; cases q with
  | some p => rfl
  | none => dsimp only; split <;> rfl

theorem event_T (a : Reg) (e : Ev) (t : ℕ) :
    ({ event a e with T := t } : Reg) = event { a with T := t } e := by
  unfold event; dsimp only; split <;> rfl

theorem tourRes_kept (a : Reg) (q : Option ℕ) (R : NodeRec) : Kept a (tourRes a q R) ∧
    (tourRes a q R).probe = a.probe ∧ (tourRes a q R).claim = a.claim ∧ (tourRes a q R).mode = a.mode ∧
    (tourRes a q R).got = a.got := by
  unfold tourRes; cases q with
  | some p => exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  | none => dsimp only; split <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

theorem event_kept (a : Reg) (e : Ev) : Kept a (event a e) ∧ (event a e).probe = a.probe ∧
    (event a e).claim = a.claim ∧ ((event a e).mode = .ret ∨ (event a e).mode = .uncover) ∧
    (event a e).got = a.got := by
  unfold event; split
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, Or.inr rfl, rfl⟩
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, Or.inl rfl, rfl⟩

/-- The numbers of a leader that has won the claimed node. -/
def wonReg (L : Reg) : Reg :=
  { L with got := true, claim := 0, vf := L.clp, t := L.t + 1, added := L.added + 1,
           s := if L.ok = 2 then L.s + 1 else L.s, ok := 0 }

/-- A successful claim: all settled, large, quota reached, or the next batch. -/
theorem claimBack_won {L : Reg} (h : L.ok ≠ 0) : claimBack { L with got := true } =
    if (wonReg L).t = (wonReg L).s then event (wonReg L) .full
    else if 2 * L.N ≤ (wonReg L).s then event (wonReg L) .big
    else if L.quota ≤ L.added + 1 then event (wonReg L) .quota
    else { wonReg L with probe := 1 } := by
  unfold claimBack
  rw [ite_eq_right (by simpa using h)]
  dsimp only
  simp only [beq_iff_eq]
  rfl

/-- **The slots of EXPAND treated here**: the leader neither claims a node, nor has one of its probers seen
a node outside the tree; or it comes back from a claim that it has won. -/
def PlainExpand (S : Snap n D k) (ld : Fin k) : Prop :=
  (S.reg ld).mode = .expand ∧
    (((S.reg ld).claim = 0 ∧ ((S.reg ld).probe = 3 →
        ∀ i, i = ld ∨ Mate S ld i → (S.reg i).resp ≠ none → (S.reg i).res = 2)) ∨
      ((S.reg ld).claim = 4 ∧ (S.reg ld).ok ≠ 0))

theorem degree_pos {S : Snap n D k} (hc : ∀ u v, Relation.ReflTransGen (PortAdj S.G) u v) (hn : 2 ≤ n)
    (b : Fin n) : 0 < S.G.degree b := by
  obtain ⟨v, hv⟩ : ∃ v : Fin n, v ≠ b := by
    by_cases h : b.val = 0
    · exact ⟨⟨1, by omega⟩, fun g => by rw [← g] at h; simp at h⟩
    · exact ⟨⟨0, by omega⟩, fun g => h (by rw [← g])⟩
  rcases (hc b v).cases_head with h | ⟨c, ⟨q, h, -⟩, -⟩
  · exact absurd h.symm hv
  · omega

theorem claimBack_T {a : Reg} (h : a.ok ≠ 0) (t : ℕ) :
    claimBack { a with got := true, T := t } = { claimBack { a with got := true } with T := t } := by
  rw [claimBack_won h]
  refine (claimBack_won (L := { a with T := t }) h).trans ?_
  by_cases c1 : (wonReg a).t = (wonReg a).s
  · rw [ite_eq_left c1]
    exact (ite_eq_left (by exact c1)).trans (event_T (wonReg a) _ t).symm
  rw [ite_eq_right c1]
  refine (ite_eq_right (by exact c1)).trans ?_
  by_cases c2 : 2 * a.N ≤ (wonReg a).s
  · refine (ite_eq_left (by exact c2)).trans ?_
    rw [ite_eq_left c2]
    exact (event_T (wonReg a) _ t).symm
  refine (ite_eq_right (by exact c2)).trans ?_
  rw [ite_eq_right c2]
  by_cases c3 : a.quota ≤ a.added + 1
  · refine (ite_eq_left (by exact c3)).trans ?_
    rw [ite_eq_left c3]
    exact (event_T (wonReg a) _ t).symm
  refine (ite_eq_right (by exact c3)).trans ?_
  rw [ite_eq_right c3]
  rfl

/-- `Exp` reads only the numbers of the register. -/
theorem Exp.congr {S : Snap n D k} {L L' : Reg} {b : Fin n} {w r : Site k} {τ : Kids (Site k)}
    {pre post : List (Visit (Site k))} {v : Visit (Site k)} (h : Exp S L b w r τ pre v post)
    (h1 : L'.lab = L.lab) (h2 : L'.t = L.t) (h3 : L'.s = L.s) (h4 : L'.mode = L.mode) (h5 : L'.ev = L.ev)
    (h6 : L'.added = L.added) (h7 : L'.quota = L.quota) (h8 : L'.dep = L.dep) (h9 : L'.down = L.down) :
    Exp S L' b w r τ pre v post := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := h
  refine ⟨?_, a2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, a10, a11, ?_, ?_, ?_⟩ <;>
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9] <;> assumption

theorem TreeAt.ok {S : Snap n D k} {N T l : ℕ} {ld : Fin k} {b : Fin n} (h : TreeAt S N T l ld)
    (hp : S.pos ld = b) (hr : Resting S ld b) : TreeOk S N T l ld b :=
  ⟨h.lead, h.lab, hp, h.only, h.rest, h.rest2, h.home, h.paths, h.apart, hr, h.ids⟩

section
variable {sn : ℕ → Snap n D k} {N T₀ j : ℕ} {ld : Fin k} {b : Fin n} {w r : Site k} {τ : Kids (Site k)}
  {pre post : List (Visit (Site k))} {v : Visit (Site k)}

theorem Kept.rfl' {L : Reg} : Kept L L := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **A new node of the tour**: the leader reads the record and the robots start to probe. -/
theorem fresh_next (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ ((sn 0).reg ld).lab ld b)
    (hE : Exp (sn 0) ((sn 0).reg ld) b w r τ pre v post) (hL : Free ((sn 0).reg ld))
    (hp : ((sn 0).reg ld).probe = 0) (hsc : ((sn 0).reg ld).scan = 0)
    (hadd : ((sn 0).reg ld).added < ((sn 0).reg ld).quota) (hlt : ((sn 0).reg ld).t < ((sn 0).reg ld).s)
    (hsm : ((sn 0).reg ld).s < 2 * N) (hv : v.came = none) (hdeg : 0 < (sn 0).G.degree b) :
    TreeNext (sn 0) (sn 8) N (j + 1) ld := by
  have a2 := hsn.hi
  have hN := (h.rest ld (by rw [h.lead]; decide)).1
  have hgot := (h.rest2 ld (by rw [h.lead]; decide)).2
  have hdn : ((sn 0).reg ld).down = true := by rw [hE.down, hv]; rfl
  refine batch_next (L := { (sn 0).reg ld with
      got := true, off := 0, vf := (siteRec (sn 0) w).kid, probe := 1 }) hsn h rfl
    (hE.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    ⟨hL.role, hL.carry, hL.cmd, hL.transit, hL.ok, hL.mv, hL.claim⟩ rfl (by exact hsc.le.trans (by decide))
    hadd hlt hsm hv rfl hdeg (fun p g => absurd g (Nat.not_lt_zero p)) ?_
  refine reach7 hsn h hE.site hE.node (Z := (sn 0).reg ld) Kept.rfl' hgot
    ⟨by omega, fun g => by omega, Or.inl hL.claim, Or.inl hE.mode⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
    ⟨le_rfl, fun _ => ⟨hE.mode, hL.claim, by exact hsc.le.trans (by decide)⟩, Or.inl hL.claim, Or.inl hE.mode⟩
    (Or.inl rfl) ?_ ?_ ?_
  · intro co c _ g1 g2
    rw [leader_expand (T := T₀) (by exact hN) rfl (by omega) (by exact hE.mode) (by decide)
      (by change ((sn 0).reg ld).probe ≠ 2; omega) (by exact hL.claim),
        expand_new (Y := { (sn 0).reg ld with T := T₀ }) hp hsc hdn g1, g2]
  · intro co _ g1
    rw [leader_expand (T := T₀) (by exact hN) rfl (by omega) (by exact hE.mode) (by decide)
      (by change ((sn 0).reg ld).probe ≠ 2; omega) (by exact hL.claim),
        expand_none (Y := { (sn 0).reg ld with T := T₀ }) hp g1]
  · intro co c T g0 g1 g2
    rw [leader_expand (T := T) (by exact hN) rfl g0 (by exact hE.mode) (by decide)
      (by change ((sn 0).reg ld).probe ≠ 2; omega) (by exact hL.claim),
        expand_new (Y := { (sn 0).reg ld with T := T }) hp hsc hdn g1, g2]

/-- **A node of the tour at a later visit**: the leader goes on. -/
theorem later_next (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ ((sn 0).reg ld).lab ld b)
    (hc : ∀ u v, Relation.ReflTransGen (PortAdj (sn 0).G) u v) (hk : k ≤ n)
    (hE : Exp (sn 0) ((sn 0).reg ld) b w r τ pre v post) (hL : Free ((sn 0).reg ld))
    (hp : ((sn 0).reg ld).probe = 0) (hsc : ((sn 0).reg ld).scan = 0)
    (hadd : ((sn 0).reg ld).added < ((sn 0).reg ld).quota) (hlt : ((sn 0).reg ld).t < ((sn 0).reg ld).s)
    (hsm : ((sn 0).reg ld).s < 2 * N) (hv : v.came ≠ none) (hnx : ((sn 0).reg ld).nx = nxt (sn 0) v)
    (hcl : ClosedTo (sn 0) ((sn 0).reg ld).lab b ((sn 0).G.degree b)) :
    TreeNext (sn 0) (sn 8) N (j + 1) ld := by
  have a2 := hsn.hi
  have hN := (h.rest ld (by rw [h.lead]; decide)).1
  have hgot := (h.rest2 ld (by rw [h.lead]; decide)).2
  have hdn : ((sn 0).reg ld).down = false := by
    rw [hE.down]; cases g : v.came with
    | none => exact absurd g hv
    | some c => rfl
  obtain ⟨k1, k2, k3, k4, k5⟩ := tourRes_kept { (sn 0).reg ld with got := true } (nxt (sn 0) v)
    (siteRec (sn 0) w)
  refine tour_step_next (L := { (sn 0).reg ld with got := true }) hsn h hc hk rfl
    (hE.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    ⟨hL.role, hL.carry, hL.cmd, hL.transit, hL.ok, hL.mv, hL.claim⟩ hp hsc hadd hlt hsm hcl ?_
  refine reach7 hsn h hE.site hE.node (Z := (sn 0).reg ld) Kept.rfl' hgot
    ⟨by omega, fun g => by omega, Or.inl hL.claim, Or.inl hE.mode⟩ k1
    ⟨by rw [k2]; exact hp.le.trans (by decide), fun g => absurd (k2.symm.trans g) (by
      change ((sn 0).reg ld).probe ≠ 1; omega), Or.inl (k3.trans hL.claim), Or.inl (k4.trans hE.mode)⟩
    (Or.inr k5) ?_ ?_ ?_
  · intro co c _ g1 g2
    rw [leader_expand (T := T₀) (by exact hN) rfl (by omega) (by exact hE.mode) (by decide)
      (by change ((sn 0).reg ld).probe ≠ 2; omega) (by exact hL.claim),
        expand_tour (Y := { (sn 0).reg ld with T := T₀ }) hp hsc hdn g1, g2,
      tourRes_T, ← hnx]
  · intro co _ g1
    rw [leader_expand (T := T₀) (by exact hN) rfl (by omega) (by exact hE.mode) (by decide)
      (by change ((sn 0).reg ld).probe ≠ 2; omega) (by exact hL.claim),
        expand_none (Y := { (sn 0).reg ld with T := T₀ }) hp g1]
  · intro co c T g0 g1 g2
    rw [leader_expand (T := T) (by exact hN) rfl g0 (by exact hE.mode) (by decide)
      (by change ((sn 0).reg ld).probe ≠ 2; omega) (by exact hL.claim),
        expand_tour (Y := { (sn 0).reg ld with T := T }) hp hsc hdn g1, g2,
      tourRes_T, ← hnx]

/-- The number of unsettled robots that the leader counts. -/
theorem nfree_all {S : Snap n D k} {N T : ℕ} (h : TreeOk S N T (S.reg ld).lab ld b) {co : List Reg}
    (hco : CoOf S ld co) (t : ℕ) : nfree { S.reg ld with T := t } co =
      (Finset.univ.filter fun i => mate (S.reg ld) (S.reg i) = true).card := by
  unfold nfree
  refine (co_count hco (mate (S.reg ld))).trans (congrArg Finset.card (Finset.ext fun i => ?_))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun g => g.2, fun g => ⟨⟨fun e => ?_, (h.resting i g).1.trans h.pos.symm⟩, g⟩⟩
  have := (mate_def (treeAt_of_ok h) i).1 g
  rw [e, h.lead] at this; cases this.1

/-- **The probers are back and have seen only own nodes**: the next ports, or the next step of the tour. -/
theorem own_next (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ ((sn 0).reg ld).lab ld b)
    (hc : ∀ u v, Relation.ReflTransGen (PortAdj (sn 0).G) u v) (hk : k ≤ n)
    (hE : Exp (sn 0) ((sn 0).reg ld) b w r τ pre v post) (hL : Free ((sn 0).reg ld))
    (hp : ((sn 0).reg ld).probe = 3) (hsc : ((sn 0).reg ld).scan ≤ 1)
    (hadd : ((sn 0).reg ld).added < ((sn 0).reg ld).quota) (hlt : ((sn 0).reg ld).t < ((sn 0).reg ld).s)
    (hsm : ((sn 0).reg ld).s < 2 * N) (hv : v.came = none)
    (hcl : ClosedTo (sn 0) ((sn 0).reg ld).lab b ((sn 0).reg ld).off) (hP : ProbeInv (sn 0) ld b w)
    (hown : ∀ i, i = ld ∨ Mate (sn 0) ld i → ((sn 0).reg i).resp ≠ none → ((sn 0).reg i).res = 2) :
    TreeNext (sn 0) (sn 8) N (j + 1) ld := by
  have a2 := hsn.hi
  have hN := (h.rest ld (by rw [h.lead]; decide)).1
  have hgot := (h.rest2 ld (by rw [h.lead]; decide)).2
  obtain ⟨-, hvf, -, hex, hall⟩ := hP
  obtain ⟨m, hm⟩ : ∃ m, m = (Finset.univ.filter fun i => mate ((sn 0).reg ld) ((sn 0).reg i) = true).card :=
    ⟨_, rfl⟩
  have hnf : ∀ co t, CoOf (sn 0) ld co → nfree { (sn 0).reg ld with T := t } co = m := fun co t g => by
    rw [hm]; exact nfree_all h g t
  have hob : ∀ co t, CoOf (sn 0) ld co → OwnBatch { (sn 0).reg ld with T := t } co := by
    rintro co t g a (rfl | ⟨g1, g2, g3⟩) g4
    · exact hown ld (Or.inl rfl) g4
    · obtain ⟨i, -, -, rfl⟩ := g.mem.1 g1
      exact hown i (Or.inr ((mate_def (treeAt_of_ok h) i).2 ⟨g2, g3⟩)) g4
  have hcl' : ∀ d, d ≤ ((sn 0).reg ld).off + m + 1 → d ≤ (sn 0).G.degree b →
      ClosedTo (sn 0) ((sn 0).reg ld).lab b d := by
    intro d hd hd' p hpd
    by_cases g : p < ((sn 0).reg ld).off
    · exact hcl p g
    · obtain ⟨i, ⟨g1, g2⟩, -⟩ := hex p (by omega) (by omega) (by omega)
      rcases hall i g1 with ⟨g3, -⟩ | ⟨p', u, g3, -, -, g4, -, -, -, g5⟩
      · rw [g2] at g3; cases g3
      · obtain rfl : p = p' := Option.some.inj (g2.symm.trans g3)
        have g6 := hown i g1 (by rw [g2]; simp)
        rcases (g5 hp).2 with g7 | g7 | g7
        · exact ⟨u, g4, g7.2⟩
        · omega
        · omega
  by_cases hd : ((sn 0).reg ld).off + m + 1 < (sn 0).G.degree b
  · refine batch_next (L := { (sn 0).reg ld with probe := 1, off := ((sn 0).reg ld).off + m + 1 }) hsn h rfl
      (hE.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      ⟨hL.role, hL.carry, hL.cmd, hL.transit, hL.ok, hL.mv, hL.claim⟩ rfl hsc
      hadd hlt hsm hv hvf hd (hcl' _ le_rfl hd.le) ?_
    have key : ∀ co, CoOf (sn 0) ld co →
        leader ((sn 0).G.degree b) (revN ((sn 0).G.rev b)) { (sn 0).reg ld with T := T₀ } co 0 =
        ({ (sn 0).reg ld with probe := 1, off := ((sn 0).reg ld).off + m + 1, T := T₀ }, none) := by
      intro co g
      rw [leader_expand (T := T₀) (by exact hN) rfl (by omega) (by exact hE.mode) (by decide)
        (by change ((sn 0).reg ld).probe ≠ 2; omega) (by exact hL.claim),
        expand_more (Y := { (sn 0).reg ld with T := T₀ }) hp hsc (hob co T₀ g) (by rw [hnf co T₀ g]; exact hd), hnf co T₀ g]
    have hcalm : Calm { (sn 0).reg ld with probe := 1, off := ((sn 0).reg ld).off + m + 1 } :=
      ⟨le_rfl, fun _ => ⟨hE.mode, hL.claim, hsc⟩, Or.inl hL.claim, Or.inl hE.mode⟩
    refine reach7 hsn h hE.site hE.node
      (Z := { (sn 0).reg ld with probe := 1, off := ((sn 0).reg ld).off + m + 1 }) ⟨rfl, rfl, rfl, rfl, rfl⟩
      hgot hcalm ⟨rfl, rfl, rfl, rfl, rfl⟩ hcalm (Or.inl rfl) (fun co _ g _ _ => key co g)
      (fun co g _ => key co g) ?_
    intro co c T g0 _ _
    exact leader_calm (T := T) (by exact hN) rfl g0 (by decide) (by decide)
      ⟨le_rfl, fun _ => ⟨hE.mode, hL.claim, hsc⟩, Or.inl hL.claim, Or.inl hE.mode⟩ (Or.inl rfl)
  · have hkid : nxt (sn 0) v = ((sn 0).reg ld).vf := by
      unfold nxt; rw [hv, hE.vsite, hvf]
    obtain ⟨k1, k2, k3, k4, k5⟩ := tourRes_kept { (sn 0).reg ld with
      probe := 0, off := ((sn 0).reg ld).off + m + 1, scan := 0, got := true } (nxt (sn 0) v)
      (siteRec (sn 0) w)
    refine tour_step_next (L := { (sn 0).reg ld with
        probe := 0, off := ((sn 0).reg ld).off + m + 1, scan := 0, got := true }) hsn h hc hk rfl
      (hE.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      ⟨hL.role, hL.carry, hL.cmd, hL.transit, hL.ok, hL.mv, hL.claim⟩ rfl rfl hadd hlt hsm
      (hcl' _ (by omega) le_rfl) ?_
    refine reach7 hsn h hE.site hE.node (Z := { (sn 0).reg ld with
        probe := 0, off := ((sn 0).reg ld).off + m + 1, scan := 3 }) ⟨rfl, rfl, rfl, rfl, rfl⟩ hgot
      ⟨Nat.zero_le 1, fun g => absurd (show (0 : ℕ) = 1 from g) (by decide), Or.inl hL.claim, Or.inl hE.mode⟩ k1
      ⟨by rw [k2]; exact Nat.zero_le 1, fun g => absurd (show (0 : ℕ) = 1 from k2.symm.trans g) (by decide),
        Or.inl (k3.trans hL.claim),
        Or.inl (k4.trans hE.mode)⟩ (Or.inr k5) ?_ ?_ ?_
    · intro co c g g1 g2
      rw [leader_expand (T := T₀) (by exact hN) rfl (by omega) (by exact hE.mode) (by decide)
        (by change ((sn 0).reg ld).probe ≠ 2; omega) (by exact hL.claim),
        expand_end (Y := { (sn 0).reg ld with T := T₀ }) hp (hob co T₀ g) (by rw [hnf co T₀ g]; exact hd), hnf co T₀ g,
        expand_scan3 (Y := { (sn 0).reg ld with T := T₀, probe := 0, off := ((sn 0).reg ld).off + m + 1, scan := 3 })
          rfl rfl g1, g2, tourRes_T, hkid]
    · intro co g g1
      rw [leader_expand (T := T₀) (by exact hN) rfl (by omega) (by exact hE.mode) (by decide)
        (by change ((sn 0).reg ld).probe ≠ 2; omega) (by exact hL.claim),
        expand_end (Y := { (sn 0).reg ld with T := T₀ }) hp (hob co T₀ g) (by rw [hnf co T₀ g]; exact hd), hnf co T₀ g,
        expand_none (Y := { (sn 0).reg ld with T := T₀, probe := 0, off := ((sn 0).reg ld).off + m + 1, scan := 3 })
          rfl g1]
    · intro co c T g0 g1 g2
      rw [leader_expand (T := T) (by exact hN) rfl g0 (by exact hE.mode) (by decide)
        (by change (0 : ℕ) ≠ 2; decide) (by exact hL.claim), expand_scan3 rfl rfl g1, g2, tourRes_T, hkid]

/-- **The leader is back from a claim that it has won**: the quota is reached, or all robots are settled,
or the tree is large; or it goes on with the ports of the same node. -/
theorem won_next (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ ((sn 0).reg ld).lab ld b)
    (hE : Exp (sn 0) (wonReg ((sn 0).reg ld)) b w r τ pre v post) (hcar : ((sn 0).reg ld).carry = true)
    (hp : ((sn 0).reg ld).probe = 0) (hcl4 : ((sn 0).reg ld).claim = 4) (hok : ((sn 0).reg ld).ok ≠ 0)
    (hsc : ((sn 0).reg ld).scan ≤ 1) (hlt : ((sn 0).reg ld).t < ((sn 0).reg ld).s)
    (hv : v.came = none) (hvf : ((sn 0).reg ld).clp = (siteRec (sn 0) w).kid)
    (hoff : ((sn 0).reg ld).off < (sn 0).G.degree b)
    (hcl : ClosedTo (sn 0) ((sn 0).reg ld).lab b ((sn 0).reg ld).off) :
    TreeNext (sn 0) (sn 8) N (j + 1) ld := by
  have a2 := hsn.hi
  obtain ⟨hN, -, htr, -, hcmd⟩ := h.rest ld (by rw [h.lead]; decide)
  obtain ⟨hmv, hgot⟩ := h.rest2 ld (by rw [h.lead]; decide)
  have hmode : ((sn 0).reg ld).mode = .expand := hE.mode
  have hFr : Free (wonReg ((sn 0).reg ld)) := ⟨h.lead, hcar, hcmd, htr, rfl, hmv, rfl⟩
  have hs' : ((sn 0).reg ld).t + 1 ≤ (wonReg ((sn 0).reg ld)).s := by
    unfold wonReg; dsimp only; split <;> omega
  have hgo : ∀ Y, Kept ((sn 0).reg ld) Y → Calm Y → (Y.probe = 1 ∨ Y.got = true) →
      claimBack { (sn 0).reg ld with got := true } = Y →
      St (sn 0) (sn 7) ((sn 0).reg ld).lab ld (sn 0).reg (sn 0).pos b (T₀ + 7) 7 Y := by
    intro Y g1 g2 g3 g4
    refine reach7 hsn h hE.site hE.node (Z := (sn 0).reg ld) Kept.rfl' hgot
      ⟨by omega, fun g => by omega, Or.inr hcl4, Or.inl hmode⟩ g1 g2 g3 ?_ ?_ ?_
    · intro co c _ g5 _
      rw [leader_claim4 (T := T₀) (by exact hN) rfl (by omega) (by exact hmode) (by decide) (by exact hp)
        (by exact hcl4), g5, ← g4]
      exact Prod.ext (claimBack_T hok T₀) rfl
    · intro co _ g5
      rw [leader_claim4 (T := T₀) (by exact hN) rfl (by omega) (by exact hmode) (by decide) (by exact hp)
        (by exact hcl4), g5]
    · intro co c T g0 g5 _
      rw [leader_claim4 (T := T) (by exact hN) rfl g0 (by exact hmode) (by decide) (by exact hp)
        (by exact hcl4), g5, ← g4]
      exact Prod.ext (claimBack_T hok T) rfl
  have hev : ∀ e, e ≠ .no → e ≠ .meet → EventOk N { wonReg ((sn 0).reg ld) with ev := e } →
      claimBack { (sn 0).reg ld with got := true } = event (wonReg ((sn 0).reg ld)) e →
      TreeNext (sn 0) (sn 8) N (j + 1) ld := by
    intro e g1 g2 g3 g4
    obtain ⟨k1, k2, k3, k4, k5⟩ := event_kept (wonReg ((sn 0).reg ld)) e
    refine event_next (L := wonReg ((sn 0).reg ld)) hsn h rfl hE hFr hp g1 g2 g3 (hgo _ k1 ?_ (Or.inr k5) g4)
    exact ⟨by rw [k2]; exact hp.le.trans (by decide), fun g => absurd ((k2.symm.trans g).symm.trans hp) (by decide),
      Or.inl k3, Or.inr k4⟩
  have hw := claimBack_won hok
  have hNN : (wonReg ((sn 0).reg ld)).t = ((sn 0).reg ld).t + 1 := rfl
  by_cases c1 : (wonReg ((sn 0).reg ld)).t = (wonReg ((sn 0).reg ld)).s
  · rw [ite_eq_left c1] at hw
    exact hev .full (by decide) (by decide) c1 hw
  rw [ite_eq_right c1] at hw
  by_cases c2 : 2 * ((sn 0).reg ld).N ≤ (wonReg ((sn 0).reg ld)).s
  · rw [ite_eq_left c2] at hw
    exact hev .big (by decide) (by decide) ⟨by change (wonReg _).t < (wonReg _).s; omega, by rw [← hN]; exact c2⟩ hw
  rw [ite_eq_right c2] at hw
  rw [hN] at c2
  by_cases c3 : ((sn 0).reg ld).quota ≤ ((sn 0).reg ld).added + 1
  · rw [ite_eq_left c3] at hw
    exact hev .quota (by decide) (by decide)
      ⟨by change (wonReg _).t < (wonReg _).s; omega, by change (wonReg _).s < _; omega⟩ hw
  rw [ite_eq_right c3] at hw
  refine batch_next (L := { wonReg ((sn 0).reg ld) with probe := 1 }) hsn h rfl
    (hE.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    ⟨hFr.role, hFr.carry, hFr.cmd, hFr.transit, hFr.ok, hFr.mv, hFr.claim⟩ rfl hsc
    (by change ((sn 0).reg ld).added + 1 < ((sn 0).reg ld).quota; omega)
    (by change (wonReg ((sn 0).reg ld)).t < (wonReg ((sn 0).reg ld)).s; omega)
    (by change (wonReg ((sn 0).reg ld)).s < _; omega) hv hvf hoff hcl (hgo _ ⟨rfl, rfl, rfl, rfl, rfl⟩ ?_ (Or.inl rfl) hw)
  exact ⟨le_rfl, fun _ => ⟨hmode, rfl, hsc⟩, Or.inl rfl, Or.inl hmode⟩

/-- **One slot of EXPAND, own nodes and the quota**: the tree makes its step.  `Guests` and `Hosts` are
about the other trees and are used only while the probers are away. -/
theorem expand_next (hsn : SlotRun sn N T₀) (hA : TreeAt (sn 0) N T₀ ((sn 0).reg ld).lab ld)
    (hcar : ((sn 0).reg ld).carry = true) (hok : ((sn 0).reg ld).claim = 0 → ((sn 0).reg ld).ok = 0)
    (hc : ∀ u v, Relation.ReflTransGen (PortAdj (sn 0).G) u v) (hk : k ≤ n)
    (hI : LeadInv (sn 0) N j ld) (hm : PlainExpand (sn 0) ld)
    (hGu : ((sn 0).reg ld).probe = 2 → Guests (sn 0) (sn 4) ((sn 0).reg ld).lab)
    (hHo : ((sn 0).reg ld).probe = 2 → Hosts (sn 0) (sn 4) ((sn 0).reg ld).lab) :
    TreeNext (sn 0) (sn 8) N (j + 1) ld := by
  obtain ⟨hmode, hm⟩ := hm
  obtain ⟨hN, -, htr, -, hcmd⟩ := hA.rest ld (by rw [hA.lead]; decide)
  obtain ⟨hmv, hgot⟩ := hA.rest2 ld (by rw [hA.lead]; decide)
  unfold LeadInv at hI
  dsimp only at hI
  obtain ⟨b, w, r, τ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hI
  rw [hmode] at h8
  dsimp only at h8
  unfold ExpandInv at h8
  dsimp only at h8
  obtain ⟨e1, e2, e3, e4, ⟨pre, v, post, e5, e6, e7, e8, e9⟩, e10⟩ := h8
  have hev : (((sn 0).reg ld).ev = .meet) = False := by rw [e1]; simp
  rw [hev] at h4
  have h7 : ((sn 0).reg ld).t < ((sn 0).reg ld).s ∧ ((sn 0).reg ld).s < 2 * N := by
    unfold EventOk at h7; rw [e1] at h7; exact h7
  rcases hm with ⟨c0, c3⟩ | ⟨c4, cok⟩
  · -- no claim
    have hL : Free ((sn 0).reg ld) := ⟨hA.lead, hcar, hcmd, htr, hok c0, hmv, c0⟩
    rw [ite_eq_right (by omega)] at h4 h5 h6
    have hE : Exp (sn 0) ((sn 0).reg ld) b w r τ pre v post :=
      ⟨h1, h2, h4, h5, h6, hmode, e1, e2, e3, e5, e6, e7.1, e7.2.1, e8⟩
    rcases e10 with ⟨p0, -, sc, hrs⟩ | ⟨off, sc, clo, ⟨-, hP⟩ | ⟨-, p, u, -, -, -, -, g | g⟩⟩
    · rw [ite_eq_right (by omega)] at h3
      have hT := hA.ok h3 hrs
      have hkn : 2 ≤ n := by
        have : ((sn 0).reg ld).s ≤ k := by
          exact (Nat.add_zero _).symm.le.trans (h6.symm.le.trans ((Finset.card_le_univ _).trans (by simp)))
        have g : 0 < τ.sites.length := by
          obtain ⟨⟨a, g, -⟩, -⟩ := h4
          rw [g]; simp [Kids.sites]
        omega
      by_cases hv : v.came = none
      · exact fresh_next hsn hT hE hL p0 sc e4 h7.1 h7.2 hv (degree_pos hc hkn b)
      · exact later_next hsn hT hc hk hE hL p0 sc e4 h7.1 h7.2 hv (e7.2.2 hv) (e9 hv).2.2
    · have hv : v.came = none := by
        by_contra g; have := (e9 g).1; rcases hP.1 with g1 | g1 <;> omega
      rcases hP.1 with p2 | p3
      · exact back_next hsn hA (hok c0) hE p2 c0 sc e4 h7.1 h7.2 hv off clo hP (hGu p2) (hHo p2)
      · rw [ite_eq_right (by omega)] at h3
        have hrs : Resting (sn 0) ld b := by
          intro i hi
          rcases hP.2.2.2.2 i (Or.inr hi) with ⟨-, g2, g3⟩ | ⟨p, u, -, -, -, -, -, g2, -, g3⟩
          · exact ⟨g3, by omega, hP.2.2.1 i hi⟩
          · exact ⟨(g3 p3).1, by omega, hP.2.2.1 i hi⟩
        exact own_next hsn (hA.ok h3 hrs) hc hk hE hL p3 sc e4 h7.1 h7.2 hv clo hP (c3 p3)
    · exact absurd g.1 (by omega)
    · exact absurd g.1 (by omega)
  · -- back from a claim
    rcases e10 with ⟨-, g, -⟩ | ⟨off, sc, clo, ⟨g, -⟩ | ⟨p0, p, u, g1, g2, -, -, g | g⟩⟩
    · omega
    · omega
    · exact absurd g.1 (by omega)
    · have hv : v.came = none := by
        by_contra g; have := (e9 g).2.1; omega
      rw [ite_eq_right (by omega)] at h3 h4
      rw [ite_eq_left ⟨c4, cok⟩] at h5
      refine won_next hsn (hA.ok h3 g.2.1) ⟨h1, h2, h4, h5, ?_, hmode, e1, ?_, ?_, e5, e6, e7.1, e7.2.1, e8⟩
        hcar p0 c4 cok sc h7.1 hv (g1.trans g2.symm) off clo
      · refine h6.trans ?_
        unfold wonReg; dsimp only
        by_cases g3 : ((sn 0).reg ld).ok = 2
        · rw [ite_eq_left ⟨c4, g3⟩, ite_eq_left g3]
        · rw [ite_eq_right (fun g => g3 g.2), ite_eq_right g3]; rfl
      · change covered τ = (((sn 0).reg ld).t + 1 - (((sn 0).reg ld).added + 1)) / 2
        rw [e2]; congr 1; omega
      · change ((sn 0).reg ld).quota = (((sn 0).reg ld).t + 1 - (((sn 0).reg ld).added + 1) + 3) / 4
        rw [e3]; congr 1; omega

end

end

section
/-! ## The first four rounds of a tree -/

/-- A leader that does nothing in the rounds 1, 2, 3. -/
def Still4 (Y : Reg) : Prop :=
  Y.role = .lead ∧ Y.cmd = .no ∧ Y.probe ≠ 2 ∧ (Y.claim = 0 ∨ Y.claim = 4) ∧
    (Y.mode = .idle ∨ Y.mode = .ret ∨ Y.mode = .uncover ∨ Y.mode = .expand ∨
      Y.mode = .cover)

section
variable {deg N : ℕ} {rv : ℕ → ℕ} {Y : Reg} {co : List Reg} {r : ℕ}

theorem still4_leader (h : Still4 Y) (hN : Y.N = N) (h1 : Y.T < L0 N) (h2 : Y.T ≠ G0 N) (hr0 : 0 < r) (hr : r < 4) :
    leader deg rv Y co r = (Y, none) := by
  obtain ⟨-, -, h3, h4, h5⟩ := h
  have hrd : rd Y co r = none := rd_got (Or.inr ⟨by omega, by omega⟩)
  unfold leader
  rw [ite_eq_right (by simp [h3]), ite_eq_right (by simp; omega)]
  dsimp only
  rw [leadStart_eq hN rfl h1 (fun _ => h2)]
  rcases h4 with h4 | h4
  · rw [ite_eq_right (by simp [h4]), ite_eq_right (by simp [h4])]
    rcases h5 with h5 | h5 | h5 | h5 | h5
    · rw [h5]; dsimp only; unfold linkStep; rw [h5]
    · rw [h5]; dsimp only; unfold retStep; rw [hrd, ite_eq_right]
      simp; omega
    · rw [h5]; dsimp only; rw [uncover_none hrd]
    · rw [h5]; dsimp only
      have : expandStep deg rv Y co r = Y := by
        rw [expandStep_eq]
        by_cases g : Y.probe = 3
        · rw [ite_eq_left (by simp [g]; omega)]
        · rw [ite_eq_right (by simp [g]), ite_eq_right (by simp [g])]
          unfold expTail
          rw [hrd]; simp
      rw [this]
    · rw [h5]; dsimp only
      cases g : Y.wait with
      | true => rw [SyncLinearCover.cover_wait g (Or.inl (by omega))]
      | false => rw [SyncLinearCover.cover_quiet g hrd]
  · rw [ite_eq_right (by simp [h4]), ite_eq_left (by simp [h4]), hrd]

/-- What the leader of a covered slot may be before round 0. -/
inductive Start (Y : Reg) (co : List Reg) : Prop
  | idle (h : Y.mode = .idle) (h1 : Y.probe = 0) (h2 : Y.claim = 0)
  | ret (h : Y.mode = .ret) (h1 : Y.probe = 0) (h2 : Y.claim = 0)
  | unc (h : Y.mode = .uncover) (h1 : Y.probe = 0) (h2 : Y.claim = 0)
  | tour (h : Y.mode = .expand) (h1 : Y.probe = 0) (h2 : Y.claim = 0) (h3 : Y.scan = 0)
  | own (h : Y.mode = .expand) (h1 : Y.probe = 3) (h2 : Y.claim = 0) (h3 : Y.scan ≤ 1) (h4 : OwnBatch Y co)
  | won (h : Y.mode = .expand) (h1 : Y.probe = 0) (h2 : Y.claim = 4) (h3 : Y.ok ≠ 0)

theorem rests_kept {L Y : Reg} (h : Kept L Y) (h1 : L.role = .lead) (h2 : L.cmd = .no) (h3 : Y.probe ≠ 2)
    (h4 : Y.claim = 0 ∨ Y.claim = 4) (h5 : Y.mode = .expand ∨ Y.mode = .ret ∨ Y.mode = .uncover) :
    Still4 Y ∧ Y.lab = L.lab := by
  obtain ⟨-, g2, g3, g4, -⟩ := h
  exact ⟨⟨g3.trans h1, g4.trans h2, h3, h4, by tauto⟩, g2⟩

/-- **Round 0**: the leader gives no command and does nothing before round 4. -/
theorem start_rests (h : Start Y co) (hN : Y.N = N) (h1 : Y.T < L0 N) (h2 : Y.mode = .idle → Y.T ≠ G0 N)
    (hrole : Y.role = .lead) (hcmd : Y.cmd = .no) (hcar : Y.carry = true) (hmv : Y.mv = none)
    (hgot : Y.got = false) (hh : ∀ c ∈ co, holder c = true → c.here ≠ 2) :
    ∃ Y', leader deg rv Y co 0 = (Y', none) ∧ Still4 Y' ∧ Y'.lab = Y.lab := by
  have hrdh : ∀ c, rd Y co 0 = some c → c.here ≠ 2 := by
    intro c g
    unfold rd at g
    split at g
    · have g1 := List.mem_of_find?_eq_some g
      have g2 := List.find?_some g
      exact hh c g1 (by simp only [Bool.and_eq_true] at g2; exact g2.1)
    · cases g
  have same : ∀ q : 0 < 7, Waits Y 0 → (Y.mode = .idle ∨ rd Y co 0 = none) →
      ∃ Y', leader deg rv Y co 0 = (Y', none) ∧ Still4 Y' ∧ Y'.lab = Y.lab := by
    intro q g1 g2
    refine ⟨Y, leader_wait hN rfl h1 h2 q g1 g2, ⟨hrole, hcmd, by rw [g1.2.2.1]; decide, Or.inl g1.2.2.2.1, ?_⟩, rfl⟩
    rcases g1.2.2.2.2 with g | ⟨g, g', -⟩ | ⟨g, -⟩ | g <;> simp [*]
  have unc : Y.probe = 0 → Y.claim = 0 → (Y.mode = .uncover ∨ (Y.mode = .ret ∧ Y.dep = 0)) →
      ∃ Y', leader deg rv Y co 0 = (Y', none) ∧ Still4 Y' ∧ Y'.lab = Y.lab := by
    intro p0 c0 hm
    refine ⟨_, leader_unc hN rfl h1 (by decide) p0 c0 (hm.imp id fun g => ⟨g.1, g.2, rfl⟩), ?_⟩
    obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, -⟩ := unStart_spec Y hm hgot hmv
    have e : rd (unStart Y) co 0 = rd Y co 0 := rd_congr u7 (u10.trans hgot.symm) co 0
    cases g : rd Y co 0 with
    | none =>
      rw [uncover_none (e.trans g)]
      exact ⟨⟨u3.trans hrole, u13.trans hcmd, by rw [u5, p0]; decide, Or.inl (u6.trans c0),
        Or.inr (Or.inr (Or.inl u1))⟩, u7⟩
    | some c =>
      have g2 := hrdh c g
      rw [uncover_visit (e.trans g) (fun q => absurd q g2)]
      obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11⟩, v12⟩ := visit_spec (unStart Y) c u1 u2
      rw [ite_eq_right g2] at v11
      refine ⟨⟨(v1.trans u3).trans hrole, (v11.trans u13).trans hcmd, by rw [v3, u5, p0]; decide,
        Or.inl ((v4.trans u6).trans c0), ?_⟩, v5.trans u7⟩
      rcases v12 with ⟨p, -, q, -⟩ | ⟨-, -, q, -⟩ | ⟨-, -, -, -, ⟨-, q, -, -, q6, q7⟩ | ⟨-, q, -⟩⟩
      · exact Or.inr (Or.inr (Or.inl q))
      · exact Or.inr (Or.inr (Or.inl q))
      · exact Or.inr (Or.inr (Or.inr (Or.inr q)))
      · exact Or.inl q
  cases h with
  | idle hm p0 c0 => exact same (by decide) ⟨hrole, hcar, p0, c0, Or.inl hm⟩ (Or.inl hm)
  | unc hm p0 c0 => exact unc p0 c0 (Or.inl hm)
  | ret hm p0 c0 =>
    by_cases hd : Y.dep = 0
    · exact unc p0 c0 (Or.inr ⟨hm, hd⟩)
    · cases g : rd Y co 0 with
      | none => exact same (by decide) ⟨hrole, hcar, p0, c0, Or.inr (Or.inr (Or.inl ⟨hm, Or.inl hd⟩))⟩ (Or.inr g)
      | some c =>
        exact ⟨_, leader_ret hN rfl h1 (by decide) p0 c0 hm hd g,
          ⟨hrole, hcmd, by change Y.probe ≠ 2; omega, Or.inl c0, Or.inr (Or.inl hm)⟩, rfl⟩
  | tour hm p0 c0 s0 =>
    refine ⟨_, leader_expand hN rfl h1 hm (by decide) (by omega) c0, ?_⟩
    cases g : rd Y co 0 with
    | none =>
      rw [expand_none p0 g]
      exact rests_kept Kept.rfl' hrole hcmd (by omega) (Or.inl c0) (Or.inl hm)
    | some c =>
      cases hd : Y.down with
      | true =>
        rw [expand_new p0 s0 hd g]
        exact rests_kept (L := Y) ⟨rfl, rfl, rfl, rfl, rfl⟩ hrole hcmd (by change (1 : ℕ) ≠ 2; decide) (Or.inl c0)
          (Or.inl hm)
      | false =>
        rw [expand_tour p0 s0 hd g]
        obtain ⟨k1, k2, k3, k4, -⟩ := tourRes_kept { Y with got := true } Y.nx (recHere c)
        exact rests_kept (L := Y) k1 hrole hcmd (by rw [k2]; change Y.probe ≠ 2; omega) (Or.inl (k3.trans c0))
          (Or.inl (k4.trans hm))
  | own hm p3 c0 s1 ho =>
    refine ⟨_, leader_expand hN rfl h1 hm (by decide) (by omega) c0, ?_⟩
    by_cases hd : Y.off + nfree Y co + 1 < deg
    · rw [expand_more p3 s1 ho hd]
      exact rests_kept (L := Y) ⟨rfl, rfl, rfl, rfl, rfl⟩ hrole hcmd (by change (1 : ℕ) ≠ 2; decide) (Or.inl c0)
        (Or.inl hm)
    · rw [expand_end p3 ho hd]
      obtain ⟨Z, hZ⟩ : ∃ Z : Reg, Z = { Y with probe := 0, off := Y.off + nfree Y co + 1, scan := 3 } := ⟨_, rfl⟩
      rw [← hZ]
      have z1 : Z.probe = 0 := by rw [hZ]
      have z2 : Z.scan = 3 := by rw [hZ]
      have z3 : Z.claim = 0 := by rw [hZ]; exact c0
      have z4 : Z.mode = .expand := by rw [hZ]; exact hm
      have z5 : Kept Y Z := by rw [hZ]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      cases g : rd Z co 0 with
      | none =>
        rw [expand_none z1 g]
        exact rests_kept z5 hrole hcmd (by omega) (Or.inl z3) (Or.inl z4)
      | some c =>
        rw [expand_scan3 z1 z2 g]
        obtain ⟨⟨a1, a2, a3, a4, a5⟩, k2, k3, k4, -⟩ :=
          tourRes_kept { Z with got := true, scan := 0 } Z.vf (recHere c)
        exact rests_kept (L := Y) ⟨a1.trans z5.1, a2.trans z5.2.1, a3.trans z5.2.2.1, a4.trans z5.2.2.2.1,
          a5.trans z5.2.2.2.2⟩ hrole hcmd (by rw [k2]; change Z.probe ≠ 2; omega) (Or.inl (k3.trans z3))
          (Or.inl (k4.trans z4))
  | won hm p0 c4 hok =>
    refine ⟨_, leader_claim4 hN rfl h1 hm (by decide) p0 c4, ?_⟩
    cases g : rd Y co 0 with
    | none => exact rests_kept (L := Y) (Y := Y) Kept.rfl' hrole hcmd (by omega) (Or.inr c4) (Or.inl hm)
    | some c =>
      dsimp only
      rw [claimBack_won hok]
      have hev : ∀ e, Still4 (event (wonReg Y) e) ∧ (event (wonReg Y) e).lab = Y.lab := by
        intro e
        obtain ⟨k1, k2, k3, k4, -⟩ := event_kept (wonReg Y) e
        exact rests_kept (L := Y) k1 hrole hcmd (by rw [k2]; change Y.probe ≠ 2; omega) (Or.inl k3) (Or.inr k4)
      split
      · exact hev _
      split
      · exact hev _
      split
      · exact hev _
      exact rests_kept (L := Y) ⟨rfl, rfl, rfl, rfl, rfl⟩ hrole hcmd (by change (1 : ℕ) ≠ 2; decide) (Or.inl rfl)
        (Or.inl hm)

end

/-- **What the tree `l` shows in round 4.**  Except for the robots in `X` it is as in a slot in which no
robot settles; a robot in `X` has one home, and if it holds a node, then a node of the tree. -/
def Mid4 (S S₄ : Snap n D k) (l T : ℕ) : Prop :=
  ∃ X : Fin k → Prop, Mid S S₄ l X S.reg S.pos T 4 ∧
    ∀ i, X i → ¬ IsSite S (i, true) ∧ (holder (S₄.reg i) = true → Own S l (S₄.pos i))

theorem mid4_x {S S₄ : Snap n D k} {l : ℕ} {i : Fin k} (h : S.role i ≠ .stl) (h' : S₄.role i ≠ .stl) :
    ¬ IsSite S (i, true) ∧ (holder (S₄.reg i) = true → Own S l (S₄.pos i)) :=
  ⟨fun g => h g.1, fun g => absurd (holder_role g) h'⟩

section
variable {sn : ℕ → Snap n D k} {N T₀ l : ℕ} {ld : Fin k} {b : Fin n}

theorem calm_mid4 (hsn : SlotRun sn N T₀) (h : CalmOk (sn 0) N T₀ l) : Mid4 (sn 0) (sn 4) l (T₀ + 4) := by
  have a1 := hsn.lo
  have a2 := hsn.hi
  have a3 := hsn.div
  refine ⟨fun _ => False, ?_, fun _ g => g.elim⟩
  have hM : ∀ r ≤ 4, Mid (sn 0) (sn r) l (fun _ => False) (sn 0).reg (sn 0).pos (T₀ + r) r := by
    intro r
    induction r with
    | zero => exact fun _ => h.mid
    | succ r ih =>
      intro hr
      exact mid_step (T := T₀ + r) (hsn.round r (by omega)) (hsn.graph r (by omega))
        (hsn.goods r (by omega)) (by omega) (by omega) (by omega) (by omega) (ih (by omega)) h.cast
        (fun _ g => g.elim)
  exact hM 4 le_rfl

/-- A tree whose leader is with its robots and gives no command in round 0. -/
theorem still_mid4 (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ l ld b)
    (hs : ∀ co, CoOf (sn 0) ld co → ∀ deg rv,
      ∃ Y', leader deg rv ((sn 0).reg ld) co 0 = (Y', none) ∧ Still4 Y') :
    Mid4 (sn 0) (sn 4) l (T₀ + 4) := by
  have a1 := hsn.lo
  have a2 := hsn.hi
  have a3 := hsn.div
  have hcmd := (h.rest ld (by rw [h.lead]; decide)).2.2.2.2
  have hlead : ∀ r < 4, ((sn r).reg ld).role = .lead → ∃ co, CoOf (sn r) ld co ∧
      ∃ deg rv, (sn (r + 1)).reg ld =
        { (leader deg rv ((sn r).reg ld) co r).1 with T := T₀ + r + 1, id := ((sn r).reg ld).id } := by
    intro r hr hl
    obtain ⟨co, hco, hreg, -⟩ := (hsn.round r (by omega)).step ld
    unfold outOf at hreg
    rw [core_lead (T := T₀ + r) (N := N) ((hsn.goods r (by omega) ld).lead hl) (by omega) (by omega),
      show (T₀ + r) % 8 = r by omega] at hreg
    exact ⟨co, hco, _, _, hreg⟩
  have hstep : ∀ r < 4, Mid (sn 0) (sn r) l (· = ld) (sn 0).reg (sn 0).pos (T₀ + r) r →
      ((sn r).reg ld).role = .lead → ((sn r).reg ld).cmd = .no →
      Mid (sn 0) (sn (r + 1)) l (· = ld) (sn 0).reg (sn 0).pos (T₀ + (r + 1)) (r + 1) := by
    intro r hr hM g1 g2
    refine mid_step (T := T₀ + r) (hsn.round r (by omega)) (hsn.graph r (by omega)) (hsn.goods r (by omega))
      (by omega) (by omega) (by omega) (by omega) hM h.cast ?_
    rintro i rfl _ _
    exact ⟨Or.inl g2, fun g => by unfold Snap.role at g; rw [g1] at g; cases g⟩
  have key : ∀ r, 0 < r → r ≤ 4 → Mid (sn 0) (sn r) l (· = ld) (sn 0).reg (sn 0).pos (T₀ + r) r ∧
      Still4 ((sn r).reg ld) := by
    intro r
    induction r with
    | zero => exact fun g => absurd g (lt_irrefl 0)
    | succ r ih =>
      intro _ hr
      by_cases h0 : r = 0
      · subst h0
        refine ⟨hstep 0 (by omega) h.st.mid h.lead hcmd, ?_⟩
        obtain ⟨co, hco, deg, rv, hreg⟩ := hlead 0 (by omega) h.lead
        obtain ⟨Y', g1, g2⟩ := hs co hco deg rv
        rw [hreg, g1]
        exact g2
      · obtain ⟨g1, g2⟩ := ih (by omega) (by omega)
        refine ⟨hstep r (by omega) g1 g2.1 g2.2.1, ?_⟩
        obtain ⟨co, hco, deg, rv, hreg⟩ := hlead r (by omega) g2.1
        obtain ⟨e1, e2⟩ : ((sn r).reg ld).N = N ∧ ((sn r).reg ld).T = T₀ + r := by
          rcases (hsn.goods r (by omega) ld).lead g2.1 with g | ⟨g, -⟩
          · exact ⟨g.2.1, g.2.2.1⟩
          · omega
        rw [hreg, still4_leader g2 e1 (by omega) (by omega) (by omega) (by omega)]
        exact g2
  obtain ⟨g1, g2⟩ := key 4 (by omega) le_rfl
  refine ⟨_, g1, ?_⟩
  rintro i rfl
  exact mid4_x (by rw [h.lead]; decide) (by unfold Snap.role; rw [g2.1]; decide)

/-- The same from the cases of `Start`. -/
theorem start_mid4 (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ l ld b)
    (hcar : ((sn 0).reg ld).carry = true) (hid : ((sn 0).reg ld).mode = .idle → T₀ ≠ G0 N)
    (hs : ∀ co, CoOf (sn 0) ld co → Start ((sn 0).reg ld) co) : Mid4 (sn 0) (sn 4) l (T₀ + 4) := by
  have a2 := hsn.hi
  obtain ⟨hN, hT, -, -, hcmd⟩ := h.rest ld (by rw [h.lead]; decide)
  obtain ⟨hmv, hgot⟩ := h.rest2 ld (by rw [h.lead]; decide)
  refine still_mid4 hsn h fun co hco deg rv => ?_
  obtain ⟨Y', g1, g2, -⟩ := start_rests (deg := deg) (rv := rv) (hs co hco) hN (by rw [hT]; omega)
    (fun g => by rw [hT]; exact hid g) h.lead hcmd hcar hmv hgot (by
      intro c hc hh
      obtain ⟨i, -, -, rfl⟩ := hco.mem.1 hc
      rw [(h.home i (holder_role hh)).1]; decide)
  exact ⟨Y', g1, g2⟩

/-- A tree whose probers are away. -/
theorem away_mid4 (hsn : SlotRun sn N T₀) (hA : TreeAt (sn 0) N T₀ l ld)
    (hld : ((sn 0).reg ld).probe = 2) (hcl : ((sn 0).reg ld).claim = 0)
    (hma : ∀ i, Mate (sn 0) ld i → ((sn 0).reg i).claim = 0) : Mid4 (sn 0) (sn 4) l (T₀ + 4) := by
  have key : ∀ r ≤ 4, Away sn T₀ l ld r := by
    intro r
    induction r with
    | zero => exact fun _ => away_zero hA
    | succ r ih => exact fun hr => away_step hsn hA hld hcl hma (by omega) (ih (by omega))
  have h4 := key 4 le_rfl
  refine ⟨_, h4.mid, fun i hi => ?_⟩
  have h1 : (sn 0).role i ≠ .stl := by
    rcases hi with rfl | hi
    · rw [hA.lead]; decide
    · rw [((mate_def hA i).1 hi).1]; decide
  obtain ⟨-, ρ, g, -⟩ := h4.out i hi
  exact mid4_x h1 (by unfold Snap.role; rw [g]; exact h1)

/-- What the other trees show in round 4. -/
theorem guests_hosts {S S₄ : Snap n D k} {T : ℕ} (h : ∀ l', l' ≠ l → Mid4 S S₄ l' T)
    (hhome : ∀ i, S.role i = .stl → (S.reg i).here = 1 ∧ (S.reg i).plen ≤ 3 ∧ (S.reg i).walk = false)
    (hpaths : ∀ i, IsSite S (i, true) →
      ∃ u, sitePos S (i, true) = some u ∧ pathEnd S u (backs (S.reg i)) = some (S.pos i)) :
    Guests S S₄ l ∧ Hosts S S₄ l := by
  have hpos : ∀ i, S.role i = .stl → sitePos S (i, (S.reg i).two) = some (midPos S (S.reg i) (S.pos i) 4) := by
    intro i hi
    unfold midPos
    cases h4 : (S.reg i).two with
    | false => rfl
    | true =>
      obtain ⟨u, h5, -⟩ := hpaths i ⟨hi, fun _ => h4⟩
      rw [h5, (tripPos_out (hhome i hi).2.1 h5).1]; rfl
  constructor
  · intro i h1 h2
    obtain ⟨X, hM, hX⟩ := h _ h2
    have h3 : S₄.role i = .stl := holder_role h1
    by_cases hXi : X i
    · obtain ⟨x, q1, q2⟩ := (hX i hXi).2 h1
      exact ⟨x, q1.1, by rw [q1.2]; exact h2, q2⟩
    obtain ⟨g1, g2⟩ := hM.back i hXi (by rw [h3]; decide) rfl
    have g3 : S.role i = .stl := by
      rcases g2 with g2 | g2
      · exact g2
      · have g4 := (hM.free i hXi g2 g1).1
        unfold Snap.role at h3
        rw [g4] at h3
        exact absurd (g2.symm.trans h3) (by decide)
    refine ⟨(i, (S.reg i).two), ⟨g3, id⟩, by rw [g1]; exact h2, ?_⟩
    rw [hpos i g3, (hM.stl i hXi g3 g1).2]
  · intro i hi hl
    obtain ⟨X, hM, hX⟩ := h _ hl
    have hXi : ¬ X i := fun g => (hX i g).1 hi
    obtain ⟨g1, g2⟩ := hM.stl i hXi hi.1 rfl
    have h2 : (S.reg i).two = true := hi.2 rfl
    refine ⟨?_, by rw [g1]; rfl, ?_⟩
    · have h3 : (S.reg i).role = .stl := hi.1
      rw [g1]; unfold holder midReg hereAt
      simp [h3, h2, (hhome i hi.1).2.2]
    · have := hpos i hi.1
      rw [h2] at this
      rw [this, g2]

end

end

section
open MobilityMatters.Survey.Dispersion.SyncLinearCover (WaitOk Covers TreeStep growInv_tree treeStep_of_next
  cover_next waitOk_slot slotRun_run)

/-! ## The joint step -/

section
variable {S S₀ : Snap n D k} {sn : ℕ → Snap n D k} {N T j l : ℕ} {ld : Fin k}

theorem growInv_treeAt (h : GrowInv S₀ S N j) (hid : ∀ i i', (S.reg i).id = (S.reg i').id → i = i')
    (hl : S.role ld = .lead) : TreeAt S N (G0 N + 8 * j) (S.reg ld).lab ld := by
  refine ⟨hl, rfl, fun i h1 h2 => growInv_only h h1 hl h2, fun i hi => ?_, fun i hi => ?_, h.home, h.paths,
    h.apart, hid⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h.rest i hi; exact ⟨a1, a2, a5, a4, a7⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h.rest i hi; exact ⟨a6, a8⟩

/-- The leader is with its robots, or the probers are away. -/
theorem plain_start {b₀ : Fin n} (hA : TreeAt S N T (S.reg ld).lab ld) (hb₀ : S.pos ld = b₀)
    (hI : LeadInv S N j ld) (hm : PlainExpand S ld) :
    (Resting S ld b₀ ∧ ∀ co, CoOf S ld co → Start (S.reg ld) co) ∨
      ((S.reg ld).probe = 2 ∧ (S.reg ld).claim = 0 ∧ ∀ i, Mate S ld i → (S.reg i).claim = 0) := by
  obtain ⟨hmode, hm⟩ := hm
  unfold LeadInv at hI
  dsimp only at hI
  obtain ⟨b, w, r, τ, -, -, h3, -, -, -, -, h8⟩ := hI
  rw [hmode] at h8
  dsimp only at h8
  unfold ExpandInv at h8
  dsimp only at h8
  obtain ⟨-, -, -, -, -, e10⟩ := h8
  have hpb : (S.reg ld).probe ≠ 2 → (S.reg ld).claim ≠ 3 → b = b₀ := by
    intro g1 g2; rw [ite_eq_right (by omega)] at h3; exact h3.symm.trans hb₀
  rcases hm with ⟨c0, c3⟩ | ⟨c4, cok⟩
  · rcases e10 with ⟨p0, -, sc, hrs⟩ | ⟨-, sc, -, ⟨-, hP⟩ | ⟨-, p, u, -, -, -, -, g | g⟩⟩
    · rw [hpb (by omega) (by omega)] at hrs
      exact Or.inl ⟨hrs, fun co _ => .tour hmode p0 c0 sc⟩
    · rcases hP.1 with p2 | p3
      · exact Or.inr ⟨p2, c0, hP.2.2.1⟩
      · have e := hpb (by omega) (by omega)
        refine Or.inl ⟨fun i hi => ?_, fun co g => .own hmode p3 c0 sc ?_⟩
        · rw [← e]
          rcases hP.2.2.2.2 i (Or.inr hi) with ⟨-, g2, g3⟩ | ⟨p, u, -, -, -, -, -, g2, -, g3⟩
          · exact ⟨g3, by omega, hP.2.2.1 i hi⟩
          · exact ⟨(g3 p3).1, by omega, hP.2.2.1 i hi⟩
        · rintro a (rfl | ⟨g1, g2, g3⟩) g4
          · exact c3 p3 ld (Or.inl rfl) g4
          · obtain ⟨i, -, -, rfl⟩ := g.mem.1 g1
            exact c3 p3 i (Or.inr ((mate_def hA i).2 ⟨g2, g3⟩)) g4
    · exact absurd g.1 (by omega)
    · exact absurd g.1 (by omega)
  · rcases e10 with ⟨-, g, -⟩ | ⟨-, sc, -, ⟨g, -⟩ | ⟨p0, p, u, -, -, -, -, g | g⟩⟩
    · omega
    · omega
    · exact absurd g.1 (by omega)
    · have hrs := g.2.1
      rw [hpb (by omega) (by omega)] at hrs
      exact Or.inl ⟨hrs, fun co _ => .won hmode p0 c4 cok⟩

theorem growInv_carry (h : GrowInv S₀ S N j) (hl : S.role ld = .lead)
    (hm : (S.reg ld).mode ≠ .idle ∨ 0 < j) : (S.reg ld).carry = true := by
  rcases h.carry ld hl with ⟨g1, g2⟩ | g
  · rcases hm with g | g
    · exact absurd g1 g
    · omega
  · exact g

/-- **What a tree in COVER shows in round 4**: the slot forms no pair and the leader is quiet, or the
later robot of the pair is with the earlier one, on a node of the tree. -/
theorem cover_mid4 {T₀ c : ℕ} (hsn : SlotRun sn N T₀)
    (h : TreeOk (sn 0) N T₀ ((sn 0).reg ld).lab ld ((sn 0).pos ld))
    (hr : SyncLinearCover.CoReady ((sn 0).reg ld) N T₀) (hI : SyncLinearCover.LeadCov (sn 0) N ld c) :
    Mid4 (sn 0) (sn 4) ((sn 0).reg ld).lab (T₀ + 4) := by
  have hlo := hsn.lo
  have hhi := hsn.hi
  obtain ⟨b, w, r, τ, h1, h2, h3, h4, -, -, -, -, h9, h10, -, pre, v, post, t1, t2, hD⟩ := hI
  rw [h3] at h
  obtain ⟨hN, hTT, -, -, hcmd⟩ := h.rest ld (by rw [h.lead]; decide)
  obtain ⟨hmv, hgot⟩ := h.rest2 ld (by rw [h.lead]; decide)
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14⟩ := SyncLinearCover.coStart_spec _ hr.mode'
  have hcar := hr.carry
  subst t2
  have hl0 : ∀ co, ∀ deg rv, leader deg rv ((sn 0).reg ld) co 0 =
      (coverStep (SyncLinearCover.coStart ((sn 0).reg ld)) co 0, none) := fun co deg rv =>
    SyncLinearCover.leader_co hN hTT (by omega) (by omega) h9 h10 hr.mode
  have hZs : SyncLinearCover.coStart ((sn 0).reg ld) = SyncLinearCover.coStart ((sn 0).reg ld) →
      Still4 (SyncLinearCover.coStart ((sn 0).reg ld)) := fun _ =>
    ⟨z2.trans h.lead, z12.trans hcmd, by rw [z3, h9]; decide, Or.inl (z4.trans h10),
      Or.inr (Or.inr (Or.inr (Or.inr z1)))⟩
  rcases hD with ⟨hD, -⟩ | ⟨hD, -⟩
  · have hem := SyncLinearCover.coEmit_eq hD.at'
    by_cases hne : emits (sn 0) v = true ∧ (SyncLinearCover.coStart ((sn 0).reg ld)).pend = true
    · -- a pair is formed
      obtain ⟨he, hpe⟩ := hne
      have hm : ((sn 0).reg ld).mode = .cover := by
        rcases hr.mode' with g | g
        · exact g
        · unfold SyncLinearCover.coStart at hpe; rw [ite_eq_left g] at hpe; cases hpe
      rw [SyncLinearCover.coStart_cover hm] at *
      obtain ⟨i, m, u, hvi, him, ⟨i1, i2, i3⟩, ⟨m1, m2, m3, m4⟩, p1, p2, p3, p4, hP⟩ :=
        SyncLinearCover.pair_sites h4 t1 hD.paired (hD.odd.1 hpe) he (hD.way hpe)
      have hps := SyncLinearCover.pairRes_spec ((sn 0).reg ld) (siteRec (sn 0) v.site) hm hmv
      dsimp only at hps
      obtain ⟨⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12⟩, y13, y14, y15, y16, y17, y18, y19, y20,
        y21, y22, y23, y24, y25, y26, y27⟩ := hps
      have hrd0 : ∀ co, CoOf (sn 0) ld co → ∀ deg rv, leader deg rv { (sn 0).reg ld with T := T₀ } co 0 =
          ({ SyncLinearCover.pairRes ((sn 0).reg ld) (siteRec (sn 0) v.site) with T := T₀ }, none) := by
        intro co hco deg rv
        rw [hvi] at h1 h2 hem ⊢
        obtain ⟨a, g1, -, g3⟩ := read0 h h1 h2 rfl hgot hgot hco T₀
        rw [SyncLinearCover.leader_co (Y := { (sn 0).reg ld with T := T₀ }) (T := T₀) hN rfl (by omega) (by omega)
          h9 h10 (Or.inl hm), SyncLinearCover.coStart_cover (Y := { (sn 0).reg ld with T := T₀ }) hm]
        rw [← g3] at hem ⊢
        rw [SyncLinearCover.cover_pair (Y := { (sn 0).reg ld with T := T₀ }) hD.wait g1 (hem.trans he) hpe,
          SyncLinearCover.pairRes_T]
      generalize SyncLinearCover.pairRes ((sn 0).reg ld) (siteRec (sn 0) v.site) = Y at *
      have hout : outs Y = (backs ((sn 0).reg ld)).reverse := by
        unfold outs backs
        obtain g | g | g : ((sn 0).reg ld).plen = 1 ∨ ((sn 0).reg ld).plen = 2 ∨ ((sn 0).reg ld).plen = 3 := by omega
        all_goals rw [y20, y21, y22, y23, g]; simp [backAt]
      have hback : backs Y = outs ((sn 0).reg ld) := by
        unfold outs backs; rw [y20, y24, y25, y26]
      have hib : (sn 0).pos i = b := by
        rw [hvi] at h2; exact Option.some.inj h2
      have hOk : SyncLinearCover.PairOk (sn 0) N T₀ ((sn 0).reg ld).lab ld i m b u Y := by
        refine ⟨h, ⟨i1, i2, i3, hib⟩, ⟨m1, m2, m3, m4⟩, him,
          ⟨y1.trans h.lead, y2.trans hcar, y3.trans h9, y4.trans h10, y13, Or.inl y15⟩, y15, y14, y18, y17,
          y7.trans hN, y5, y6, by omega, by rw [hout]; exact p4, by rw [hback]; exact p3⟩
      have hst := lead_step (r := 0) hsn (by omega) h.st h.cast h.lead (Or.inl hcmd) y5 y6 hrd0
      have h4' := SyncLinearCover.pair_rounds hsn hOk (SyncLinearCover.pair_first hOk hst) 3 (by omega)
      have hu : Own (sn 0) ((sn 0).reg ld).lab u :=
        ⟨(m, false), ⟨⟨m1, fun g => by cases g⟩, m2⟩, by rw [← m4]; rfl⟩
      refine ⟨_, h4'.mid, fun q hq => ?_⟩
      rcases hq with rfl | rfl | rfl
      · refine mid4_x (by rw [h.lead]; decide) ?_
        unfold Snap.role; rw [h4'.lead.1]
        change Y.role ≠ .stl
        rw [y1, show ((sn 0).reg q).role = .lead from h.lead]; decide
      · refine ⟨fun g => absurd (i3.symm.trans (g.2 rfl)) (by decide), fun _ => ?_⟩
        rw [h4'.walker.2, (tripPos_out hOk.plen.2 hOk.out).1]
        exact hu
      · refine ⟨fun g => absurd (m3.symm.trans (g.2 rfl)) (by decide), fun _ => ?_⟩
        rw [h4'.mate.2]; exact hu
    · -- no pair is formed
      refine still_mid4 hsn h fun co hco deg rv => ⟨_, hl0 co deg rv, ?_⟩
      have hvb : ∀ a, rd ((sn 0).reg ld) co 0 = some a → recHere a = siteRec (sn 0) v.site := by
        intro a g
        rcases hv' : v.site with ⟨i, d⟩
        rw [hv'] at h1 h2
        cases d with
        | false =>
          obtain ⟨c, g1, -, g3⟩ := read0 h h1 h2 rfl hgot hgot hco T₀
          have g1 : rd ((sn 0).reg ld) co 0 = some c := g1
          rw [Option.some.inj (g.symm.trans g1)]; exact g3
        | true =>
          have := read0_none h h1 h2 rfl hgot hgot hco T₀
          exact absurd (g.symm.trans this) (by simp)
      have e : rd (SyncLinearCover.coStart ((sn 0).reg ld)) co 0 = rd ((sn 0).reg ld) co 0 := rd_congr z5 z14 co 0
      cases g : rd ((sn 0).reg ld) co 0 with
      | none => rw [SyncLinearCover.cover_quiet hD.wait (e.trans g)]; exact hZs rfl
      | some a =>
        rw [SyncLinearCover.cover_go hD.wait (e.trans g) (by rw [hvb a g, hem]; exact hne)]
        have g1 := SyncLinearCover.goRes_rests (R := recHere a) z1 (z13.trans hmv) hD.wait (z2.trans h.lead) hcar
          (z3.trans h9) (z4.trans h10)
        have g2 := (SyncLinearCover.goRes_spec (SyncLinearCover.coStart ((sn 0).reg ld)) (recHere a) z1
          (z13.trans hmv) hD.wait (z3.trans h9) (z4.trans h10)).2.2.1
        exact ⟨g1.1, g2.trans (z12.trans hcmd), by rw [g1.2.2.1]; decide, Or.inl g1.2.2.2.1,
          g1.2.2.2.2.2.elim (fun g => Or.inr (Or.inr (Or.inr (Or.inr g))))
            fun g => Or.inr (Or.inr (Or.inr (Or.inl g.1)))⟩
  · refine still_mid4 hsn h fun co _ deg rv => ⟨_, hl0 co deg rv, ?_⟩
    rw [SyncLinearCover.cover_wait hD.wait (Or.inl (by decide))]
    exact hZs rfl

/-- What the tree `l` shows in round 4, for each mode treated. -/
theorem growInv_mid4 (hsn : SlotRun sn N (G0 N + 8 * j)) (h : GrowInv S₀ (sn 0) N j)
    (hP : ∀ i, PhaseReg N (G0 N) (S₀.reg i))
    (hid : ∀ i i', ((sn 0).reg i).id = ((sn 0).reg i').id → i = i')
    (hW : WaitOk (sn 0))
    (hm : ∀ ld, (sn 0).role ld = .lead → ((sn 0).reg ld).lab = l →
      Light (sn 0) j ld ∨ Covers (sn 0) j ld ∨ PlainExpand (sn 0) ld) :
    Mid4 (sn 0) (sn 4) l (G0 N + 8 * j + 4) := by
  by_cases hl : ∃ ld, (sn 0).role ld = .lead ∧ ((sn 0).reg ld).lab = l
  · obtain ⟨ld, h1, rfl⟩ := hl
    rcases hm ld h1 rfl with g | g | g
    · obtain ⟨p0, c0, hr⟩ := leadInv_zero (h.lead ld h1) (g.imp id (Or.imp id And.left))
      refine start_mid4 hsn (growInv_treeOk h hid h1 hr) (growInv_carry h h1 ?_) (fun q => ?_) fun co _ => ?_
      · rcases g with g | g | g
        · left; rw [g]; decide
        · left; rw [g]; decide
        · exact Or.inr g.2
      · rcases g with g | g | g
        · rw [g] at q; cases q
        · rw [g] at q; cases q
        · omega
      · rcases g with g | g | g
        · exact .ret g p0 c0
        · exact .unc g p0 c0
        · exact .idle g.1 p0 c0
    · obtain ⟨c, hc⟩ := SyncLinearCover.leadCov_of_inv (h.lead ld h1) (hW ld h1) g
      obtain ⟨b, w, r, τ, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12⟩ := id hc
      refine cover_mid4 hsn (growInv_treeOk h hid h1 (by rw [q3]; exact q11))
        ⟨g.imp id fun g => ⟨g.1, by rw [g.2]; rfl⟩, q9, q10, ?_⟩ hc
      unfold SyncLinearCover.coStart
      split
      · rfl
      · rename_i e; exact growInv_carry h h1 (Or.inl e)
    · have hA := growInv_treeAt h hid h1
      rcases plain_start hA rfl (h.lead ld h1) g with ⟨g1, g2⟩ | ⟨g1, g2, g3⟩
      · exact start_mid4 hsn (hA.ok rfl g1) (growInv_carry h h1 (Or.inl (by rw [g.1]; decide)))
          (fun q => by rw [g.1] at q; cases q) g2
      · exact away_mid4 hsn hA g1 g2 g3
  · exact calm_mid4 hsn (growInv_calmOk h hP fun i g1 g2 => hl ⟨i, g1, g2⟩)

/-- **The step of one tree in a slot of EXPAND that is treated here, among other trees.**  The other
leaders may be in any mode, but while the probers of `ld` are away no other tree may claim a node or act
on a foreign node (`ho`). -/
theorem plain_next (hsn : SlotRun sn N (G0 N + 8 * j)) (h : GrowInv S₀ (sn 0) N j) (hW : WaitOk (sn 0))
    (hP : ∀ i, PhaseReg N (G0 N) (S₀.reg i))
    (hid : ∀ i i', ((sn 0).reg i).id = ((sn 0).reg i').id → i = i')
    (hc : ∀ u v, Relation.ReflTransGen (PortAdj (sn 0).G) u v) (hk : k ≤ n) (hl : (sn 0).role ld = .lead)
    (hm : PlainExpand (sn 0) ld)
    (ho : ((sn 0).reg ld).probe = 2 → ∀ i, i ≠ ld → (sn 0).role i = .lead →
      Light (sn 0) j i ∨ Covers (sn 0) j i ∨ PlainExpand (sn 0) i) :
    TreeNext (sn 0) (sn 8) N (j + 1) ld := by
  have hGH : ((sn 0).reg ld).probe = 2 →
      Guests (sn 0) (sn 4) ((sn 0).reg ld).lab ∧ Hosts (sn 0) (sn 4) ((sn 0).reg ld).lab := by
    intro p2
    refine guests_hosts (T := G0 N + 8 * j + 4) (fun l' hl' => growInv_mid4 hsn h hP hid hW fun i g1 g2 =>
      ho p2 i (fun e => hl' (by rw [← g2, e])) g1) (fun i hi => ?_) h.paths
    exact ⟨(h.home i hi).1, (h.home i hi).2.1, (h.rest i (by rw [hi]; decide)).2.2.2.1⟩
  exact expand_next hsn (growInv_treeAt h hid hl) (growInv_carry h hl (Or.inl (by rw [hm.1]; decide)))
    (h.answer ld hl) hc hk (h.lead ld hl) hm (fun p => (hGH p).1) (fun p => (hGH p).2)

/-- **The joint step, all modes**, for the slots in which no leader claims a node or acts on a foreign
node. -/
theorem growInv_plain (hsn : SlotRun sn N (G0 N + 8 * j)) (h : GrowInv S₀ (sn 0) N j) (hW : WaitOk (sn 0))
    (hP : ∀ i, PhaseReg N (G0 N) (S₀.reg i))
    (hid : ∀ i i', ((sn 0).reg i).id = ((sn 0).reg i').id → i = i')
    (hc : ∀ u v, Relation.ReflTransGen (PortAdj (sn 0).G) u v) (hk : k ≤ n)
    (hm : ∀ ld, (sn 0).role ld = .lead →
      Light (sn 0) j ld ∨ Covers (sn 0) j ld ∨ PlainExpand (sn 0) ld) :
    GrowInv S₀ (sn 8) N (j + 1) ∧ WaitOk (sn 8) := by
  refine ⟨growInv_tree hsn h hP fun ld hl => ?_, waitOk_slot hsn hW 8 le_rfl⟩
  rcases hm ld hl with g | g | g
  · exact treeStep_of_next (hsn.graph 8 le_rfl) h (light_next hsn h hid hl g)
  · exact cover_next hsn h hW hid hl g
  · exact treeStep_of_next (hsn.graph 8 le_rfl) h
      (plain_next hsn h hW hP hid hc hk hl g fun _ i _ => hm i)

/-- **The same in a run**: a part of the induction step of `GrowInvOk`. -/
theorem growInv_plain_run (R : Run n D k) (hs : Sync R) (s j : ℕ)
    (hU : Unified (snap R (start s)) (snap R (slotT s 0)) (2 ^ s)) (hj : j + 1 < growSlots s)
    (h : GrowInv (snap R (slotT s 0)) (snap R (slotT s j)) (2 ^ s) j) (hW : WaitOk (snap R (slotT s j)))
    (hm : ∀ ld, (snap R (slotT s j)).role ld = .lead → Light (snap R (slotT s j)) j ld ∨
      Covers (snap R (slotT s j)) j ld ∨ PlainExpand (snap R (slotT s j)) ld) :
    GrowInv (snap R (slotT s 0)) (snap R (slotT s (j + 1))) (2 ^ s) (j + 1) ∧
      WaitOk (snap R (slotT s (j + 1))) := by
  obtain ⟨hsn, hid⟩ := slotRun_run R hs s j hU hj h
  have e : slotT s (j + 1) = slotT s j + 8 := by unfold slotT; omega
  rw [e]
  exact growInv_plain hsn h hW hU.regs hid R.hconn R.hkn hm

end

end

end MobilityMatters.Survey.Dispersion.SyncLinearExpand
