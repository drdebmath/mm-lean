module

public import MobilityMatters.Techniques.LinearDispersion.SyncLinearExpand
public import MobilityMatters.Techniques.LinearDispersion.SyncLinearTours

@[expose] public section

/-!
# The staged rule of `SyncLinearDesign`: claimed and foreign nodes, and the joint step of phase G (hub task 7724)

The growth phase (phase G) of the rule `slRule`, **our own completion of [Kshemkalyani2025Almost] §8.1
p. 21 (Theorem 8.1; merging idea p. 20), never the printed algorithm**.  `SyncLinearExpand` treats the slots of
EXPAND in which no leader claims a node or meets a foreign one.  This file

* proves the slot step (`TreeStep`) for a leader that claims a node: the decision, the slot at the new node
  (won or lost), and with `SyncLinearExpand` the return;
* proves it for a leader that meets a foreign node, with the door and the event `meet`;
* removes the condition on the other trees while the probers of a tree are away;
* proves the joint step for all modes, and with the base case of `SyncLinearTours` the statement `GrowInvOk`.

## Status

`Tree` is short for: `SlotRun`; `TreeOk` of the tree of the leader (all its robots are at the leader's node).
`Joint` is short for: `SlotRun` at slot `j`; `GrowInv`, `WaitOk` and `StepOk` at `j`; `PhaseReg` at the end of phase
U; different identifiers.

| source | Lean name | hypotheses | status |
|---|---|---|---|
| `LeadInv` alone does not go on: it allows `dmv ≠ 0` between two slots | `dmv_breaks` | none (one snapshot, 2 robots; **not a run**) | PROVED (counterexample) |
| the missing clause `StepOk`, which goes on | `stepOk_slot`, `stepOk_start` | `SlotRun`, `StepOk`, `got = false` for the leaders; `PhaseReg` | PROVED |
| the decision: the leader writes the port and leaves with one robot | `claim_next` | `Tree`; `Exp`; `Free`; `probe = 3`; `dmv = 0`; `added < quota`; `t < s < 2N`; first visit; `off < degree`; closed up to `off`; `ProbeInv`; no answer 3, some answer at most 1 | PROVED |
| at the new node, rounds 0 to 4 | `claim_four`, `beaten_iff` | `SlotRun`; `Claims` | PROVED |
| the node is lost: the slot | `lost_end` | `SlotRun`; `Claims`; `Lost` | PROVED |
| the node is won: a neutral robot, the claimer or the leader settles | `won_end` | `SlotRun`; `Calm0`; `Claims`; neutral robots on different nodes; not `Lost` | PROVED |
| the tree with its new leaf | `treeInv_graft`, `won_step` | same graph; `Claims`; `WonEnd`; `ClaimTree`; no other site is at the node at the end | PROVED (the last one is `won_alone`) |
| the tree without it | `lost_step` | same graph; `Claims`; `Still8`; the register and node of the leader, and its robots back; `ClaimTree`; the node is foreign at the end | PROVED (the last one is `lost_foreign`) |
| a robot has seen a foreign node | `foreign_next` | `Tree`; `Exp`; `Free`; `probe = 3`; `t < s < 2N`; `ProbeInv`; some answer 3 | PROVED |
| back from a lost claim | `lost_next` | `Tree`; the site `w` of the node; `TreeInv` with the pending port at `w`; mode EXPAND; `carry`; `probe = 0`; `claim = 4`; `ok = 0`; the port `clp` leads to a foreign node; numbers of nodes and robots; `t < s < 2N`; `2 * covered ≤ t`; an entry of the tour at `w` with the depth of the leader | PROVED |
| what every tree shows in round 4 | `all_show` | `Joint` | PROVED |
| `SyncLinearExpand.Guests` and `Hosts`, always | `guests_show` | `Show4` of the other trees (`all_show`) | PROVED |
| a won node belongs to nobody else at the end | `won_alone` | `Joint`; connected graph, `k ≤ n`; `Claims`; not `Lost`; `WonEnd` | PROVED |
| a lost node is foreign at the end | `lost_foreign` | `Joint`; `Claims`; `Lost`; foreign nodes stay foreign | PROVED |
| the step of every tree in every mode | `every_step` | `Joint`; connected graph, `k ≤ n`; the robot leads | PROVED |
| **the joint step, all modes** | `growInv_next` | `Joint`; connected graph, `k ≤ n` | PROVED |
| the same in a run | `growInv_next_run` | `Sync R`; `Unified`; `j + 1 < growSlots s`; `GrowInv`, `WaitOk`, `StepOk` at `j` | PROVED |
| **`SyncLinearPhases.GrowInvOk`** | `growInvOk` | none beyond those in the statement (`Sync R`, `StageInv`, `Unified`, `j < growSlots s`) | PROVED (base case: `SyncLinearTours.growInv_start`) |
| `SyncLinearDesign.CoverOk`, `UncoverOk` | `coverOk`, `uncoverOk` | none beyond those in the statements | PROVED (by `SyncLinearTours.coverOk_of_grow`, `uncoverOk_of_grow`) |
| `SyncLinearDesign.ExpandOk`, `GrowEndOk`, `RegOk` | `SyncLinearSettle.expandOk`, `SyncLinearSettle.growEndOk`, `SyncLinearSettle.regOk` | | PROVED there (`RegOk 1792`) |

No survey row follows from this file.  Everything here is a proof; no computation was run for it.

## The missing clause

`LeadInv` does not say that the scratch register `dmv` is 0 between two slots.  With `dmv = 1` a leader that leaves
for a new node changes its depth, and `LeadInv` fails after the slot (`dmv_breaks`).  The rule never reaches such a
snapshot from the start of phase G: `StepOk` holds there and goes on.  It is carried next to `GrowInv`, as `WaitOk`
is, so no definition of `SyncLinearPhases` had to change.

## What is not covered

No obligation of `SyncLinearDesign` is left open here.  The hypotheses of `stage_step` and `exists_syncLinearCert_of_obligations` are discharged as follows: `StartOk` by `SyncLinearPhases.startOk`, `UnifyOk` by `SyncLinearUnify.unifyOk`, `LinkOk` by `SyncLinearLink.linkOk`, `CoverOk` and `UncoverOk` by `coverOk` and `uncoverOk` in this file, and `ExpandOk`, `GrowEndOk` and `RegOk` (as `RegOk 1792`) by `SyncLinearSettle.expandOk`, `SyncLinearSettle.growEndOk` and `SyncLinearSettle.regOk`.

## The argument

* **Commands.**  A leader of these slots gives one command, `setf` or `door`, and repeats it to the end of the slot.
  The robot settled at the node obeys in the rounds in which it is there (`settler_obey`); obeying twice changes
  nothing (`recOf_twice`).  So the slot is a slot without commands after one written record (`put`, `treeStep_put`).
* **Two leaders at one node.**  A leader looks for a holder in rounds 0 and 4, and in round 4 for claimants with a
  smaller label (`Lost`).  Every node of a tree is held in one of the two rounds (`held_sites`).  Two winners at
  one node would each have the smaller label (`won_alone`).  If a node is lost to a claimant, the claimant with the
  least label wins it or somebody holds it (`lost_foreign`).
* **Probers.**  New robots settle only from round 4 on and are seen first in round 5, while probers look in rounds 0
  and 4.  So a node claimed in the same slot is still empty for them, and `Guests` holds in every slot (`all_show`).
* **The new leaf** is put before the first child of its parent (`graft`), so the entries of the tour before the
  leader stay (`graft_tour`).

Import closure: 44 files (budget 60).

Moved from `Survey/Dispersion/SyncLinearClaim.lean` (hub task 445), names and namespace unchanged: dispersion and
leader election both use it.
-/

namespace MobilityMatters.Survey.Dispersion.SyncLinearClaim
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.SyncLinearDesign
open MobilityMatters.Survey.Dispersion.SyncLinearPhases
open MobilityMatters.Survey.Dispersion.SyncLinearGrow
open MobilityMatters.Survey.Dispersion.SyncLinearExpand

variable {n D k : ℕ}

section
/-! ## The register of a leader between two rounds -/

/-- **The clause that `LeadInv` lacks**, with what makes it inductive over the rounds: before round `r`
of a slot the field `dmv` is 0, or the leader has made its tour step and neither probes nor claims. -/
structure StepReg (r : ℕ) (a : Reg) : Prop where
  mode : a.mode ≠ .expand → a.probe = 0 ∧ a.claim = 0
  claim : a.claim ≠ 0 → a.probe = 0
  scan : a.probe ≠ 0 ∨ a.claim ≠ 0 → a.scan ≤ 1
  le : a.scan ≤ 3
  one : a.claim = 1 → a.scan = 1
  two : a.claim = 2 → 5 ≤ r
  dmv : a.dmv = 0 ∨ (a.got = true ∧ a.probe = 0 ∧ a.claim = 0)

variable {deg : ℕ} {rv : ℕ → ℕ} {a b : Reg} {co : List Reg} {r r' : ℕ}

/-- The next register: `StepReg` for the next round, and no new claim of the kind 3. -/
def StepTo (r : ℕ) (a b : Reg) : Prop := b.role = .lead → StepReg r b ∧ (b.claim = 3 → a.claim = 3)

/-- `StepReg` reads seven fields. -/
theorem StepReg.of (h : StepReg r a) (hr : r ≤ r') (h1 : b.mode = a.mode) (h2 : b.probe = a.probe)
    (h3 : b.claim = a.claim) (h4 : b.scan = a.scan) (h5 : b.dmv = a.dmv) (h6 : a.got = true → b.got = true) :
    StepReg r' b := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h
  refine ⟨by rw [h1, h2, h3]; exact g1, by rw [h2, h3]; exact g2, by rw [h2, h3, h4]; exact g3,
    by rw [h4]; exact g4, by rw [h3, h4]; exact g5, by rw [h3]; exact fun g => (g6 g).trans hr, ?_⟩
  rw [h5, h2, h3]; exact g7.imp id fun g => ⟨h6 g.1, g.2⟩

/-- A leader at rest or on its tour: it has read, and neither probes nor claims. -/
theorem stepReg_done (h1 : a.got = true) (h2 : a.probe = 0) (h3 : a.claim = 0) (h4 : a.scan ≤ 3) :
    StepReg r a := by
  refine ⟨fun _ => ⟨h2, h3⟩, fun _ => h2, fun g => ?_, h4, fun g => ?_, fun g => ?_, Or.inr ⟨h1, h2, h3⟩⟩ <;> omega

theorem tourStep_done {R : NodeRec} (hb : tourStep a R = some b) : b.got = a.got ∧ b.probe = a.probe ∧
    b.claim = a.claim ∧ b.scan = a.scan := by
  unfold tourStep at hb
  split at hb
  · cases hb; exact ⟨rfl, rfl, rfl, rfl⟩
  · split at hb
    · cases hb
    · cases hb; exact ⟨rfl, rfl, rfl, rfl⟩

theorem rd_some {c : Reg} (h : rd a co r = some c) : a.got = false ∧ (r = 0 ∨ r = 4) := by
  unfold rd at h
  split at h
  · rename_i g; simp at g; exact ⟨g.2, g.1⟩
  · cases h

theorem stepTo_cover (h : StepReg r a) (hm : a.mode = .cover) : StepTo (r + 1) a (coverStep a co r) := by
  obtain ⟨p0, c0⟩ := h.mode (by rw [hm]; decide)
  have hs := h.le
  have hsame : StepReg (r + 1) a := h.of (by omega) rfl rfl rfl rfl rfl id
  have fin : ∀ x : Reg, x.got = true → x.probe = 0 → x.claim = 0 → x.scan ≤ 3 →
      StepReg (r + 1) x ∧ (x.claim = 3 → a.claim = 3) :=
    fun x g1 g2 g3 g4 => ⟨stepReg_done g1 g2 g3 g4, fun g => by omega⟩
  intro _
  by_cases hw : a.wait = true
  · by_cases hg : r = 4 ∧ a.got = false
    · obtain ⟨rfl, hg⟩ := hg
      rw [SyncLinearCover.cover_leave hw hg]; unfold SyncLinearCover.leaveRes
      dsimp only
      by_cases c1 : a.lk = 1
      · simp only [c1]; exact fin _ rfl p0 c0 hs
      · by_cases c2 : a.lk = 2
        · simp only [c2]; exact fin _ rfl p0 c0 hs
        · rw [ite_eq_right c1, ite_eq_right c2]
          exact fin _ rfl rfl rfl (Nat.zero_le _)
    · rw [SyncLinearCover.cover_wait hw (by by_cases h4 : r = 4 <;> simp_all)]; exact ⟨hsame, id⟩
  · have hw : a.wait = false := by simpa using hw
    cases hrd : rd a co r with
    | none => rw [SyncLinearCover.cover_quiet hw hrd]; exact ⟨hsame, id⟩
    | some c =>
      by_cases hne : SyncLinearCover.coEmit a (recHere c) = true ∧ a.pend = true
      · rw [SyncLinearCover.cover_pair hw hrd hne.1 hne.2]; unfold SyncLinearCover.pairRes
        cases nextQ a (recHere c) with
        | some p => exact fin _ rfl p0 c0 hs
        | none =>
          dsimp only
          split <;> exact fin _ rfl p0 c0 hs
      · rw [SyncLinearCover.cover_go hw hrd hne]; unfold SyncLinearCover.goRes
        dsimp only
        have q : ∀ c : Prop, [Decidable c] → ∀ y z : Reg, (y.got = true ∧ y.probe = 0 ∧ y.claim = 0 ∧ y.scan ≤ 3) →
            (z.got = true ∧ z.probe = 0 ∧ z.claim = 0 ∧ z.scan ≤ 3) → (if c then y else z).got = true ∧
              (if c then y else z).probe = 0 ∧ (if c then y else z).claim = 0 ∧ (if c then y else z).scan ≤ 3 := by
          intro c _ y z g1 g2; split <;> assumption
        split
        · rename_i hb
          obtain ⟨g1, g2, g3, g4⟩ := tourStep_done hb
          obtain ⟨q1, q2, q3, q4⟩ := q (SyncLinearCover.coEmit a (recHere c) = true)
            { a with got := true, pend := true, plen := 0 } { a with got := true } ⟨rfl, p0, c0, hs⟩ ⟨rfl, p0, c0, hs⟩
          exact fin _ (g1.trans q1) (g2.trans q2) (g3.trans q3) (g4.le.trans q4)
        · refine fin _ ?_ rfl rfl (Nat.zero_le _)
          change (if _ then _ else _ : Reg).got = true
          split <;> rfl

theorem stepTo_uncover (h : StepReg r a) (p0 : a.probe = 0) (c0 : a.claim = 0) :
    StepTo (r + 1) a (uncoverStep a co r) := by
  have hs := h.le
  intro hro
  unfold uncoverStep at hro ⊢
  split at hro
  · exact ⟨h.of (by omega) rfl rfl rfl rfl rfl id, id⟩
  · dsimp only at hro ⊢
    split at hro
    · exact absurd hro (by simp [becomeSet, stlReg])
    · rename_i c1
      rw [ite_eq_right c1]
      split
      · rename_i hb
        obtain ⟨g1, g2, g3, g4⟩ := tourStep_done hb
        refine ⟨stepReg_done (g1.trans ?_) (g2.trans ?_) (g3.trans ?_) (g4.le.trans ?_), fun g => ?_⟩
        · split <;> rfl
        · split <;> exact p0
        · split <;> exact c0
        · split <;> exact hs
        · rw [g3] at g; split at g <;> exact g
      · repeat' split
        all_goals exact ⟨stepReg_done rfl p0 c0 hs, id⟩

theorem stepTo_ret (h : StepReg r a) (hm : a.mode = .ret) (hgr : r = 0 → a.got = false) :
    StepTo (r + 1) a (retStep a co r) := by
  obtain ⟨p0, c0⟩ := h.mode (by rw [hm]; decide)
  have hs := h.le
  unfold retStep
  split
  · rename_i g
    simp only [Bool.and_eq_true, beq_iff_eq] at g
    have hd : a.dmv = 0 := h.dmv.resolve_right fun q => by rw [hgr g.2] at q; cases q.1
    have h' : StepReg r { startTour a .uncover with got := false } :=
      ⟨fun _ => ⟨p0, c0⟩, fun _ => p0, fun q => by rcases q with q | q; exacts [absurd p0 q, absurd c0 q], hs,
        fun q => by have : a.claim = 1 := q; omega, fun q => by have : a.claim = 2 := q; omega, Or.inl hd⟩
    exact stepTo_uncover h' p0 c0
  · intro _
    split
    · exact ⟨h.of (by omega) rfl rfl rfl rfl rfl id, id⟩
    · exact ⟨stepReg_done rfl p0 c0 hs, id⟩

theorem event_done (e : Ev) (h1 : a.got = true) (h2 : a.probe = 0) (h3 : a.claim = 0) :
    StepReg r (event a e) ∧ ((event a e).claim = 3 → b.claim = 3) := by
  unfold event
  split
  · exact ⟨stepReg_done h1 h2 h3 (Nat.zero_le _), fun g => by have : a.claim = 3 := g; omega⟩
  · exact ⟨stepReg_done h1 h2 h3 (Nat.zero_le _), fun g => by have : a.claim = 3 := g; omega⟩

theorem tourRes_done (q : Option ℕ) (R : NodeRec) (h1 : a.got = true) (h2 : a.probe = 0) (h3 : a.claim = 0)
    (h4 : a.scan ≤ 3) : StepReg r (tourRes a q R) ∧ ((tourRes a q R).claim = 3 → b.claim = 3) := by
  unfold tourRes
  repeat' split
  all_goals exact ⟨stepReg_done h1 h2 h3 h4, fun g => by have : a.claim = 3 := g; omega⟩

theorem stepTo_tail (h : StepReg r a) (hm : a.mode = .expand) (hp : a.probe ≠ 2 ∧ a.probe ≠ 3 ∧ a.probe ≤ 3)
    (hc : a.claim ≤ 2) (hcs : a.claim ≠ 0 → a.scan = 1 ∨ 5 ≤ r)
    : StepTo (r + 1) a (expTail a co r) := by
  have hsame : StepReg (r + 1) a := h.of (by omega) rfl rfl rfl rfl rfl id
  have hs := h.le
  intro _
  unfold expTail
  split
  · exact ⟨hsame, id⟩
  · rename_i s1
    split
    · exact ⟨hsame, id⟩
    · rename_i s0
      simp only [beq_iff_eq, Bool.and_eq_true, not_and] at s1 s0
      cases hrd : rd a co r with
      | none => exact ⟨hsame, id⟩
      | some c =>
        dsimp only
        obtain ⟨g0, r0⟩ := rd_some hrd
        have c0 : a.claim = 0 := by
          by_contra g; rcases hcs g with q | q
          · exact s1 q
          · omega
        have p0 : a.probe = 0 := by
          by_contra g
          have := h.scan (Or.inl g)
          have := s0 (by omega); omega
        have d0 : a.dmv = 0 := h.dmv.resolve_right fun q => by rw [g0] at q; cases q.1
        split
        · exact event_done _ rfl p0 c0
        · split
          · exact tourRes_done _ _ rfl p0 c0 (Nat.zero_le _)
          · split
            · rename_i s2 s3 _
              simp only [beq_iff_eq] at s2 s3
              have sc : a.scan = 0 := by omega
              refine ⟨⟨fun g => absurd hm g, fun g => absurd c0 g, fun _ => ?_, hs, fun g => ?_, fun g => ?_, Or.inl d0⟩, id⟩
              · change a.scan ≤ 1; omega
              · have : a.claim = 1 := g; omega
              · have : a.claim = 2 := g; omega
            · exact tourRes_done _ _ rfl p0 c0 hs

theorem stepTo_expand (h : StepReg r a) (hm : a.mode = .expand) (hp : a.probe ≠ 2 ∧ a.probe ≤ 3)
    (hc : a.claim ≤ 2) : StepTo (r + 1) a (expandStep deg rv a co r) := by
  have hsame : StepReg (r + 1) a := h.of (by omega) rfl rfl rfl rfl rfl id
  rw [expandStep_eq]
  split
  · exact fun _ => ⟨hsame, id⟩
  · split
    · rename_i p3
      simp only [beq_iff_eq] at p3
      have c0 : a.claim = 0 := by by_contra g; have := h.claim g; omega
      have d0 : a.dmv = 0 := h.dmv.resolve_right fun q => by have := q.2.1; omega
      have s1 := h.scan (Or.inl (by omega))
      have key : ∀ A : Reg, StepReg r A → A.mode = .expand → A.probe ≠ 2 ∧ A.probe ≠ 3 ∧ A.probe ≤ 3 → A.claim ≤ 2 →
          (A.claim ≠ 0 → A.scan = 1 ∨ 5 ≤ r) → StepTo (r + 1) a (expTail A co r) := by
        intro A g1 g2 g3 g4 g5 g6
        obtain ⟨q1, q2⟩ := stepTo_tail (co := co) g1 g2 g3 g4 g5 g6
        exact ⟨q1, fun q => by have := q2 q; omega⟩
      unfold expandDecide
      dsimp only
      repeat' split
      · exact key _ ⟨fun g => absurd hm g, fun _ => rfl, fun g => by rcases g with g | g; exacts [absurd rfl g, absurd c0 g],
          by change 2 ≤ 3; omega, fun g => by have : a.claim = 1 := g; omega, fun g => by have : a.claim = 2 := g; omega, Or.inl d0⟩
          hm ⟨by change 0 ≠ 2; omega, by change 0 ≠ 3; omega, Nat.zero_le _⟩ (by change a.claim ≤ 2; omega)
          (fun g => absurd c0 g)
      · exact key _ ⟨fun g => absurd hm g, fun _ => rfl, fun _ => le_rfl,
          by change 1 ≤ 3; omega, fun _ => rfl, fun g => by have : 1 = 2 := g; omega, Or.inl d0⟩
          hm ⟨by change 0 ≠ 2; omega, by change 0 ≠ 3; omega, Nat.zero_le _⟩ (by change 1 ≤ 2; omega)
          (fun _ => Or.inl rfl)
      · exact key _ ⟨fun g => absurd hm g, fun g => absurd c0 g, fun _ => s1,
          by change a.scan ≤ 3; omega, fun g => by have : a.claim = 1 := g; omega, fun g => by have : a.claim = 2 := g; omega, Or.inl d0⟩
          hm ⟨by change 1 ≠ 2; omega, by change 1 ≠ 3; omega, by change 1 ≤ 3; omega⟩ (by change a.claim ≤ 2; omega)
          (fun g => absurd c0 g)
      · exact key _ ⟨fun g => absurd hm g, fun _ => rfl, fun g => by rcases g with g | g; exacts [absurd rfl g, absurd c0 g],
          by change 3 ≤ 3; omega, fun g => by have : a.claim = 1 := g; omega, fun g => by have : a.claim = 2 := g; omega, Or.inl d0⟩
          hm ⟨by change 0 ≠ 2; omega, by change 0 ≠ 3; omega, Nat.zero_le _⟩ (by change a.claim ≤ 2; omega)
          (fun g => absurd c0 g)
    · rename_i p3
      simp only [beq_iff_eq] at p3
      refine stepTo_tail h hm ⟨hp.1, p3, hp.2⟩ hc fun g => ?_
      have : a.claim = 1 ∨ a.claim = 2 := by omega
      exact this.imp h.one h.two

/-- What the claiming leader sees in round 4: somebody holds the node, or a rival with a smaller label. -/
def Beaten (a : Reg) (co : List Reg) : Prop :=
  a.ok = 3 ∨ (∃ b ∈ co, holder b = true) ∨ ∃ b ∈ co, b.role = .lead ∧ b.claim = 3 ∧ b.lab < a.lab

/-- The register of the leader after it has lost the node. -/
def lostReg (a : Reg) : Reg := { a with ok := 0, claim := 2, mv := a.retp }

/-- The register of the leader after it has won the node; `x = 2` if a neutral robot is there. -/
def takeReg (a : Reg) (x : ℕ) : Reg :=
  { issue a .take a.retp a.vf none with ok := x, claim := 2, mv := a.retp }

theorem away_lost (h : Beaten a co) : claimAway a co 4 = lostReg a := by
  unfold claimAway
  dsimp only
  rw [ite_eq_left (by rfl), ite_eq_left]
  · rfl
  · rcases h with h | ⟨b, h1, h2⟩ | ⟨b, h1, h2, h3, h4⟩
    · simp [h]
    · have : co.any holder = true := List.any_eq_true.2 ⟨b, h1, h2⟩
      simp [this]
    · simp only [Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨b, h1, by simp [h2, h3, h4]⟩

theorem away_won (h : ¬ Beaten a co) : claimAway a co 4 =
    if (∀ b ∈ co, b.role ≠ .neu) ∧ nfree a co = 0 then becomeSet a {} a.retp a.vf
      else takeReg a (if ∃ b ∈ co, b.role = .neu then 2 else 1) := by
  unfold Beaten at h
  push Not at h
  obtain ⟨h1, h2, h3⟩ := h
  have e : co.any holder = false := by
    rw [List.any_eq_false]; intro b hb; exact h2 b hb
  have hn : (co.any fun b => b.role == .neu) = true ↔ ∃ b ∈ co, b.role = .neu := by
    simp [List.any_eq_true]
  unfold claimAway
  dsimp only
  rw [ite_eq_left (by rfl), ite_eq_right]
  · by_cases c : ∃ b ∈ co, b.role = .neu
    · have c' := hn.2 c
      have c2 : ¬ ((∀ b ∈ co, b.role ≠ .neu) ∧ nfree a co = 0) := fun g => by
        obtain ⟨b, h1, h2⟩ := c; exact g.1 b h1 h2
      rw [ite_eq_right c2, ite_eq_left c]
      simp only [c']; rfl
    · have c' : (co.any fun b => b.role == .neu) = false := by
        rw [← Bool.not_eq_true, hn]; exact c
      have c2 : ∀ b ∈ co, b.role ≠ .neu := fun b h1 h2 => c ⟨b, h1, h2⟩
      rw [ite_eq_right c]
      by_cases d : nfree a co = 0
      · have q : (∀ b ∈ co, b.role ≠ .neu) ∧ nfree a co = 0 := ⟨c2, d⟩
        rw [ite_eq_left q, ite_eq_left (by simp [c', d])]
      · have q : ¬ ((∀ b ∈ co, b.role ≠ .neu) ∧ nfree a co = 0) := fun g => d g.2
        rw [ite_eq_right q, ite_eq_right (by simp [d])]
        simp only [c']; rfl
  · simp only [e, Bool.or_eq_true, List.any_eq_true, not_or, not_exists, not_and]
    refine ⟨by simpa using h1, fun b hb g => ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at g
    exact absurd g.2 (by have := h3 b hb g.1.1 g.1.2; omega)

theorem away_other (hr : r ≠ 4) : claimAway a co r =
    { a with ok := if r = 0 ∧ co.any holder = true then 3 else a.ok } := by
  unfold claimAway
  dsimp only
  rw [ite_eq_right (by simpa using hr)]
  congr 1
  by_cases h : r = 0
  · simp [h]
  · simp [h, hr]

theorem stepTo_away (h : StepReg r a) (hc : a.claim = 3) : StepTo (r + 1) a (claimAway a co r) := by
  have p0 := h.claim (by omega)
  have s1 := h.scan (Or.inr (by omega))
  have hm : a.mode = .expand := by
    by_contra g; have := (h.mode g).2; omega
  have d0 : a.dmv = 0 := h.dmv.resolve_right fun q => by have := q.2.2; omega
  intro hro
  by_cases r4 : r = 4
  · subst r4
    have two : ∀ A : Reg, A.mode = a.mode → A.probe = a.probe → A.claim = 2 → A.scan = a.scan → A.dmv = a.dmv →
        StepReg (4 + 1) A ∧ (A.claim = 3 → a.claim = 3) := by
      intro A q1 q2 q3 q4 q5
      exact ⟨⟨fun g => absurd (q1.trans hm) g, fun _ => q2.trans p0, fun _ => by omega, by omega, fun g => by omega,
        fun _ => by omega, Or.inl (q5.trans d0)⟩, fun g => by omega⟩
    by_cases hB : Beaten a co
    · rw [away_lost hB]; exact two _ rfl rfl rfl rfl rfl
    · rw [away_won hB] at hro ⊢
      split at hro
      · cases hro
      · rename_i g; rw [ite_eq_right g]; exact two _ rfl rfl rfl rfl rfl
  · rw [away_other r4]
    exact ⟨h.of (by omega) rfl rfl rfl rfl rfl id, id⟩

theorem stepTo_back (h : StepReg r a) (hc : a.claim = 4) (_hg : a.got = false) :
    StepTo (r + 1) a (claimBack { a with got := true }) := by
  have p0 := h.claim (by omega)
  have s1 := h.scan (Or.inr (by omega))
  have hm : a.mode = .expand := by
    by_contra g; have := (h.mode g).2; omega
  have d0 : a.dmv = 0 := h.dmv.resolve_right fun q => by have := q.2.2; omega
  intro _
  unfold claimBack
  dsimp only
  repeat' split
  · exact event_done _ rfl p0 rfl
  all_goals first
    | exact event_done _ rfl p0 rfl
    | exact ⟨⟨fun g => absurd hm g, fun g => absurd rfl g, fun _ => s1, by change a.scan ≤ 3; omega,
        fun g => (by cases g), fun g => (by cases g), Or.inl d0⟩, fun g => (by cases g)⟩

/-- **Rounds 0 to 6** of any leader of phase G. -/
theorem stepTo_leader {l N T : ℕ} (h0 : LL0 l N T a) (hT : T < L0 N) (h : StepReg r a) (hr : r < 7)
    (hgr : r = 0 → a.got = false) (hp3 : a.probe ≤ 3) (hc4 : a.claim ≤ 4) :
    StepTo (r + 1) a (leader deg rv a co r).1 := by
  have hs := leadStart_ll h0 hT
  unfold leader
  split
  · rename_i p2
    simp only [beq_iff_eq] at p2
    unfold prober
    intro _
    have e : ∀ x : ℕ, StepReg (r + 1) { a with res := x } := fun x => h.of (by omega) rfl rfl rfl rfl rfl id
    repeat' split
    · exact ⟨e _, id⟩
    · exact ⟨e _, id⟩
    · rename_i g; simp only [beq_iff_eq] at g; omega
    · exact ⟨h.of (by omega) rfl rfl rfl rfl rfl id, id⟩
  · rename_i p2
    simp only [beq_iff_eq] at p2
    rw [ite_eq_right (by simp; omega)]
    dsimp only
    have h1 : StepReg r (leadStart a) ∧ (leadStart a).claim = a.claim ∧ (leadStart a).probe = a.probe ∧
        (leadStart a).got = a.got := by
      unfold leadStart
      split
      · rename_i g
        simp only [Bool.and_eq_true, beq_iff_eq] at g
        obtain ⟨q1, q2⟩ := h.mode (by rw [g.2]; decide)
        refine ⟨⟨fun _ => ⟨q1, q2⟩, fun _ => q1, h.scan, h.le, h.one, h.two, h.dmv⟩, rfl, rfl, rfl⟩
      · rename_i g
        have hN : a.N = N ∧ a.T = T := by
          rcases h0 with g | ⟨-, -, -, g⟩ <;> exact ⟨g.2.1, g.2.2.1⟩
        rw [ite_eq_right (by rw [hN.1, hN.2]; simp; omega)]
        exact ⟨h, rfl, rfl, rfl⟩
    obtain ⟨h1, e1, e2, e3⟩ := h1
    generalize leadStart a = c at hs h1 e1 e2 e3
    have trans : ∀ x, StepTo (r + 1) c x → StepTo (r + 1) a x := by
      intro x q1 q2; rw [← e1]; exact q1 q2
    apply trans
    split
    · rename_i g; exact stepTo_away h1 (by simpa using g)
    · rename_i c3
      split
      · rename_i g
        split
        · exact fun _ => ⟨h1.of (by omega) rfl rfl rfl rfl rfl id, id⟩
        · rename_i hrd; exact stepTo_back h1 (by simpa using g) (rd_some hrd).1
      · rename_i c4
        simp only [beq_iff_eq] at c3 c4
        split
        · rename_i g; exact stepTo_cover h1 g
        · rename_i g; exact stepTo_expand h1 g ⟨by omega, by omega⟩ (by omega)
        · rename_i g; exact stepTo_ret h1 g fun q => e3.trans (hgr q)
        · rename_i g; obtain ⟨q1, q2⟩ := h1.mode (by rw [g]; decide); exact stepTo_uncover h1 q1 q2
        · rw [linkStep_idle hs.2.2.2.2.2.2.2.2] <;> first
            | assumption
            | exact fun _ => ⟨h1.of (by omega) rfl rfl rfl rfl rfl id, id⟩

/-- **Round 7.** -/
theorem step_seven (h : StepReg 7 a) : StepReg 0 (leader deg rv a co 7).1 := by
  unfold leader
  split
  · rename_i p2
    simp only [beq_iff_eq] at p2
    have c0 : a.claim = 0 := by by_contra g; have := h.claim g; omega
    have d0 : a.dmv = 0 := h.dmv.resolve_right fun q => by have := q.2.1; omega
    have hm : a.mode = .expand := by by_contra g; have := (h.mode g).1; omega
    have s1 := h.scan (Or.inl (by omega))
    exact ⟨fun g => absurd hm g, fun g => absurd c0 g, fun _ => s1, h.le, fun g => absurd c0 (by
      have : a.claim = 1 := g; omega), fun g => absurd c0 (by have : a.claim = 2 := g; omega), Or.inl d0⟩
  · rw [ite_eq_left (by rfl)]
    split
    · rename_i p1
      simp only [beq_iff_eq] at p1
      have c0 : a.claim = 0 := by by_contra g; have := h.claim g; omega
      have d0 : a.dmv = 0 := h.dmv.resolve_right fun q => by have := q.2.1; omega
      have hm : a.mode = .expand := by by_contra g; have := (h.mode g).1; omega
      have s1 := h.scan (Or.inl (by omega))
      unfold startProbe
      split <;> exact ⟨fun g => absurd hm g, fun g => absurd c0 g, fun _ => s1, h.le, fun g => absurd c0 (by
        have : a.claim = 1 := g; omega), fun g => absurd c0 (by have : a.claim = 2 := g; omega), Or.inl d0⟩
    · dsimp only
      have e : ∀ x : Reg, x.mode = a.mode → x.probe = a.probe → x.scan = a.scan → StepReg 0 { x with
          dep := newDep a, claim := if (a.claim == 1) = true then 3 else if (a.claim == 2) = true then 4 else a.claim,
          mv := none, cmd := .no, dmv := 0, got := false } := by
        intro x q1 q2 q3
        have hz : (if (a.claim == 1) = true then 3 else if (a.claim == 2) = true then 4 else a.claim) ≠ 0 → a.claim ≠ 0 := by
          intro g g'; rw [g'] at g; exact g rfl
        have hone : (if (a.claim == 1) = true then 3 else if (a.claim == 2) = true then 4 else a.claim) ≠ 1 ∧
            (if (a.claim == 1) = true then 3 else if (a.claim == 2) = true then 4 else a.claim) ≠ 2 := by
          simp only [beq_iff_eq]; split
          · omega
          · split <;> omega
        refine ⟨fun g => ?_, fun g => q2.trans (h.claim (hz g)), fun g => ?_, ?_, fun g => absurd g hone.1,
          fun g => absurd g hone.2, Or.inl rfl⟩
        · obtain ⟨w1, w2⟩ := h.mode (by rw [← q1]; exact g)
          refine ⟨q2.trans w1, ?_⟩
          by_contra g'; exact hz g' w2
        · change x.scan ≤ 1; rw [q3]
          rcases g with g | g
          · exact h.scan (Or.inl (by rw [← q2]; exact g))
          · exact h.scan (Or.inr (hz g))
        · change x.scan ≤ 3; rw [q3]; exact h.le
      refine e _ ?_ ?_ ?_ <;> (repeat' split) <;> rfl

theorem leader_stay (hr : r < 7) : (leader deg rv a co r).2 = none := by
  unfold leader
  split
  · unfold prober; repeat' split
    · rfl
    · rfl
    · rename_i g; simp only [beq_iff_eq] at g; omega
    · rfl
  · rw [ite_eq_right (by simp; omega)]

/-- The two bounds that go with `StepReg`. -/
def Bd (a : Reg) : Prop := a.probe ≤ 3 ∧ a.claim ≤ 4

theorem bd_tour (h : Bd a) {R : NodeRec} (hb : tourStep a R = some b) : Bd b := by
  obtain ⟨-, q1, q2, -⟩ := tourStep_done hb
  exact ⟨q1.trans_le h.1, q2.trans_le h.2⟩

theorem bd_event (h : Bd a) (e : Ev) : Bd (event a e) := by
  unfold event; split <;> exact ⟨h.1, h.2⟩

theorem bd_cover (h : Bd a) : Bd (coverStep a co r) := by
  by_cases hw : a.wait = true
  · by_cases hg : r = 4 ∧ a.got = false
    · obtain ⟨rfl, hg⟩ := hg
      rw [SyncLinearCover.cover_leave hw hg]; unfold SyncLinearCover.leaveRes
      dsimp only
      by_cases c1 : a.lk = 1
      · simp only [c1]; exact h
      · by_cases c2 : a.lk = 2
        · simp only [c2]; exact h
        · rw [ite_eq_right c1, ite_eq_right c2]
          exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · rw [SyncLinearCover.cover_wait hw (by by_cases h4 : r = 4 <;> simp_all)]; exact h
  · have hw : a.wait = false := by simpa using hw
    cases hrd : rd a co r with
    | none => rw [SyncLinearCover.cover_quiet hw hrd]; exact h
    | some c =>
      by_cases hne : SyncLinearCover.coEmit a (recHere c) = true ∧ a.pend = true
      · rw [SyncLinearCover.cover_pair hw hrd hne.1 hne.2]; unfold SyncLinearCover.pairRes
        cases nextQ a (recHere c) with
        | some p => exact h
        | none =>
          dsimp only
          split <;> exact h
      · rw [SyncLinearCover.cover_go hw hrd hne]; unfold SyncLinearCover.goRes
        dsimp only
        split
        · rename_i hb
          refine bd_tour ?_ hb
          split <;> exact ⟨h.1, h.2⟩
        · exact ⟨Nat.zero_le _, Nat.zero_le _⟩

theorem bd_uncover (h : Bd a) : Bd (uncoverStep a co r) := by
  unfold uncoverStep
  dsimp only
  split
  · exact h
  · split
    · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · split
      · rename_i g; refine bd_tour ?_ g; split <;> exact ⟨h.1, h.2⟩
      · repeat' split
        all_goals exact ⟨h.1, h.2⟩

theorem bd_ret (h : Bd a) : Bd (retStep a co r) := by
  unfold retStep
  split
  · exact bd_uncover ⟨h.1, h.2⟩
  · split <;> exact ⟨h.1, h.2⟩

theorem bd_decide (h : Bd a) : Bd (expandDecide deg rv a co) := by
  unfold expandDecide
  dsimp only
  repeat' split
  all_goals exact ⟨by first | exact Nat.zero_le _ | exact (by decide : 1 ≤ 3), by first | exact h.2 | exact (by decide : 1 ≤ 4)⟩

theorem bd_expand (h : Bd a) : Bd (expandStep deg rv a co r) := by
  rw [expandStep_eq]
  have key : ∀ A, Bd A → Bd (expTail A co r) := by
    intro A h
    unfold expTail
    repeat' split
    all_goals first
      | exact h
      | exact ⟨h.1, h.2⟩
      | (refine bd_event ?_ _; exact ⟨h.1, h.2⟩)
      | exact ⟨(by decide : 1 ≤ 3), h.2⟩
      | (unfold tourRes; repeat' split
         all_goals exact ⟨h.1, h.2⟩)
  split
  · exact h
  · split
    · exact key _ (bd_decide h)
    · exact key _ h

theorem bd_away (h : Bd a) : Bd (claimAway a co r) := by
  unfold claimAway
  dsimp only
  repeat' split
  all_goals exact ⟨by first | exact h.1 | exact Nat.zero_le _, by first | exact h.2 | exact Nat.zero_le _ | exact (by decide : 2 ≤ 4)⟩

theorem bd_back (h : Bd a) : Bd (claimBack a) := by
  unfold claimBack
  dsimp only
  repeat' split
  all_goals first
    | (refine bd_event ?_ _; exact ⟨h.1, Nat.zero_le _⟩)
    | exact ⟨(by decide : 1 ≤ 3), Nat.zero_le _⟩

theorem bd_leader {l N T : ℕ} (h0 : LL0 l N T a) (hT : T < L0 N) (h : Bd a) : Bd (leader deg rv a co r).1 := by
  have hs := leadStart_ll h0 hT
  have h1 : Bd (leadStart a) := by
    unfold leadStart
    repeat' split
    all_goals exact ⟨h.1, h.2⟩
  unfold leader
  split
  · unfold prober
    repeat' split
    all_goals exact ⟨by first | exact h.1 | exact (by decide : 3 ≤ 3), h.2⟩
  · split
    · split
      · unfold startProbe
        repeat' split
        all_goals exact ⟨by first | exact h.1 | exact (by decide : 3 ≤ 3) | exact (by decide : 2 ≤ 3), h.2⟩
      · dsimp only
        refine ⟨?_, ?_⟩
        · refine le_of_eq_of_le ?_ h.1
          change (match a.mv with | some p => _ | none => _ : Reg).probe = _
          repeat' split
          all_goals rfl
        · change (if _ then 3 else if _ then 4 else a.claim) ≤ 4
          have := h.2
          split
          · omega
          · split <;> omega
    · dsimp only
      generalize leadStart a = c at hs h1
      repeat' split
      · exact bd_away h1
      · exact h1
      · exact bd_back ⟨h1.1, h1.2⟩
      · exact bd_cover h1
      · exact bd_expand h1
      · exact bd_ret h1
      · exact bd_uncover h1
      · rw [linkStep_idle hs.2.2.2.2.2.2.2.2] <;> assumption
end

/-- **The clause that `ExpandInv` lacks**, for all leaders and all modes. -/
def StepOk (S : Snap n D k) : Prop := ∀ i, S.role i = .lead → StepReg 0 (S.reg i) ∧ Bd (S.reg i)

/-- Inside a slot: the clause goes on, and nobody begins a claim before round 7. -/
theorem stepOk_rounds {sn : ℕ → Snap n D k} {N T₀ : ℕ} (hsn : SlotRun sn N T₀) (h : StepOk (sn 0))
    (hg0 : ∀ i, (sn 0).role i = .lead → ((sn 0).reg i).got = false) :
    ∀ r ≤ 7, ∀ i, (sn r).role i = .lead → (sn 0).role i = .lead ∧ StepReg r ((sn r).reg i) ∧
      Bd ((sn r).reg i) ∧ (((sn r).reg i).claim = 3 → ((sn 0).reg i).claim = 3) := by
  intro r
  induction r with
  | zero => intro _ i hi; exact ⟨hi, (h i hi).1, (h i hi).2, id⟩
  | succ r ih =>
    intro hr i hi
    have h1 := hsn.lo
    have h2 := hsn.hi
    have hg := hsn.goods r (by omega)
    have hl : (sn r).role i = .lead :=
      (round_good (hsn.round r (by omega)) hg (by omega) (by omega) i).2.2.1 hi
    obtain ⟨q0, q1, q2, q3⟩ := ih (by omega) i hl
    obtain ⟨co, -, hreg, -⟩ := (hsn.round r (by omega)).step i
    unfold outOf at hreg
    rw [core_lead ((hg i).lead hl) (by omega) (by omega)] at hreg
    have hr8 : (T₀ + r) % 8 = r := by have := hsn.div; omega
    rw [hr8] at hreg
    unfold Snap.role at hi
    rw [hreg] at hi ⊢
    have := stepTo_leader ((hg i).lead hl) (by omega) q1 (by omega)
      (fun e => by subst e; exact hg0 i hl) q2.1 q2.2 hi
    have hb := bd_leader (deg := (sn r).G.degree ((sn r).pos i)) (rv := revN ((sn r).G.rev ((sn r).pos i))) (co := co) (r := r) ((hg i).lead hl) (by omega) q2
    exact ⟨q0, this.1.of le_rfl rfl rfl rfl rfl rfl id, ⟨hb.1, hb.2⟩, fun e => q3 (this.2 e)⟩

/-- It goes on in every slot of phase G, whatever the leaders do. -/
theorem stepOk_slot {sn : ℕ → Snap n D k} {N T₀ : ℕ} (hsn : SlotRun sn N T₀) (h : StepOk (sn 0))
    (hg0 : ∀ i, (sn 0).role i = .lead → ((sn 0).reg i).got = false) : StepOk (sn 8) := by
  intro i hi
  have h1 := hsn.lo
  have h2 := hsn.hi
  have hg := hsn.goods 7 (by omega)
  have hl : (sn 7).role i = .lead :=
    (round_good (hsn.round 7 (by omega)) hg (by omega) (by omega) i).2.2.1 hi
  obtain ⟨-, q1, q2, -⟩ := stepOk_rounds hsn h hg0 7 le_rfl i hl
  obtain ⟨co, -, hreg, -⟩ := (hsn.round 7 (by omega)).step i
  unfold outOf at hreg
  rw [core_lead ((hg i).lead hl) (by omega) (by omega)] at hreg
  have hr8 : (T₀ + 7) % 8 = 7 := by have := hsn.div; omega
  rw [hr8] at hreg
  change StepReg 0 ((sn (7 + 1)).reg i) ∧ Bd ((sn (7 + 1)).reg i)
  rw [hreg]
  have hb := bd_leader (deg := (sn 7).G.degree ((sn 7).pos i)) (rv := revN ((sn 7).G.rev ((sn 7).pos i))) (co := co) (r := 7) ((hg i).lead hl) (by omega) q2
  exact ⟨(step_seven q1).of le_rfl rfl rfl rfl rfl rfl id, hb.1, hb.2⟩

theorem stepOk_start {S : Snap n D k} {N T : ℕ} (h : ∀ i, PhaseReg N T (S.reg i)) : StepOk S := by
  intro i hi
  unfold Snap.role at hi
  rcases h i with g | ⟨lab, r, g, -⟩ | ⟨lab, g⟩ | ⟨lab, s, t, e, g⟩ <;> rw [g] at hi ⊢
  · cases hi
  · cases hi
  · cases hi
  · exact ⟨⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => Nat.zero_le _, Nat.zero_le _, fun g => (by cases g),
      fun g => (by cases g), Or.inl rfl⟩, Nat.zero_le _, Nat.zero_le _⟩

/-- Between two slots `dmv` is 0. -/
theorem StepOk.dmv {S : Snap n D k} {i : Fin k} (h : StepOk S) (hi : S.role i = .lead)
    (hg : (S.reg i).got = false) : (S.reg i).dmv = 0 :=
  (h i hi).1.dmv.resolve_right fun q => by rw [hg] at q; cases q.1

section
/-! ## The snapshot that shows why `StepOk` is needed -/

/-- The settled robot of `dmvSnap`, with the port `o` as its first child. -/
def dmvStl (o : Option ℕ) (T : ℕ) : Reg := stlReg 0 0 2 T { root := true, kid := o }

/-- The leader of `dmvSnap`: back from port 1, where it saw nobody, with a wrong `dmv = 1`. -/
def dmvLead (T : ℕ) : Reg :=
  { leadReg 1 0 2 T 2 1 .no with
    mode := .expand, carry := true, down := true, probe := 3, res := 0, resp := some 1,
    retp := some 0, quota := 1, off := 1, dmv := 1 }

/-- The leader from round 1 on: it takes the node behind port 1. -/
def dmvGo (T : ℕ) : Reg :=
  { dmvLead T with cmd := .setf, a1 := some 1, probe := 0, claim := 1, clp := some 1, retp := some 0,
                   mv := some 1, got := true, scan := 1 }

/-- One settled robot and its leader on node 0 of `gapGraph`, `N = 2`. -/
def dmvSnap : Snap 2 2 2 := ⟨gapGraph, fun _ => 0, ![dmvStl none 328, dmvLead 328]⟩

theorem dmv_good (i : Fin 2) : Good 2 328 (dmvSnap.reg i) := by
  match i with
  | 0 => exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩)
  | 1 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))

theorem dmv_site (x : Site 2) : OwnSite dmvSnap 0 x ↔ x = (0, false) := by
  revert x
  unfold OwnSite IsSite Snap.role
  decide

/-- `LeadInv` holds in `dmvSnap`, for every number of the slot. -/
theorem dmv_inv (j : ℕ) : LeadInv dmvSnap 2 j 1 := by
  have hs : OwnSite dmvSnap 0 (0, false) := (dmv_site _).2 rfl
  have hown : Own dmvSnap 0 0 := ⟨_, hs, rfl⟩
  have hnot : ¬ Own dmvSnap 0 1 := by
    rintro ⟨x, h1, h2⟩
    rw [(dmv_site x).1 h1] at h2
    exact absurd (Option.some.inj h2 : (0 : Fin 2) = 1) (by decide)
  have hm : ∀ i, ¬ Mate dmvSnap 1 i := by unfold Mate; decide
  refine ⟨0, (0, false), (0, false), .node (0, false) .nil .nil, hs, rfl, rfl, ?_, rfl, ?_,
    ⟨by decide, by decide⟩, ?_⟩
  · refine ⟨⟨.nil, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun x hx _ => (dmv_site x).1 hx, fun x => ?_,
      by simp [Kids.sites], fun x hx => ?_, fun h => ?_, fun _ x hx => ?_⟩
    · change x ∈ _ ↔ OwnSite dmvSnap 0 x
      rw [dmv_site]; simp [Kids.sites]
    · rw [(dmv_site x).1 hx]; exact ⟨rfl, rfl, rfl⟩
    · exact absurd h (by decide)
    · rw [(dmv_site x).1 hx]; rfl
  · rw [Finset.filter_true_of_mem (by unfold Snap.role; decide)]; rfl
  · refine ⟨rfl, rfl, rfl, by decide,
      ⟨[], ⟨(0, false), 0, none⟩, [], rfl, rfl, ⟨rfl, rfl, fun h => absurd rfl h⟩,
        fun z hz => (List.not_mem_nil hz).elim, fun h => absurd rfl h⟩,
      Or.inr ⟨by decide, by decide, fun p hp => ?_, Or.inl ⟨rfl, Or.inr rfl, rfl, fun i hi => (hm i hi).elim,
        fun p h1 h2 _ => ?_, fun i hi => ?_⟩⟩⟩
    · have hp : p < 1 := hp
      obtain rfl : p = 0 := by omega
      exact ⟨0, rfl, hown⟩
    · have h1 : 1 ≤ p := h1
      have h2 : p < 2 := h2
      obtain rfl : p = 1 := by omega
      exact ⟨1, ⟨Or.inl rfl, rfl⟩, fun i hi => hi.1.resolve_right (hm i)⟩
    · obtain rfl := hi.resolve_right (hm i)
      exact Or.inr ⟨1, 1, rfl, le_rfl, by decide, rfl, rfl, rfl, fun h => absurd h (by decide),
        fun _ => ⟨rfl, Or.inr (Or.inr ⟨by decide, hnot⟩)⟩⟩

/-- The rounds 0 to 6 of a slot that begins with `dmvSnap`. -/
theorem dmv_rounds {sn : ℕ → Snap 2 2 2} (h0 : sn 0 = dmvSnap) (hsn : SlotRun sn 2 328) :
    ∀ r < 7, (∀ i, (sn (r + 1)).pos i = 0) ∧
      (sn (r + 1)).reg 0 = dmvStl (if r = 0 then none else some 1) (328 + (r + 1)) ∧
      (sn (r + 1)).reg 1 = dmvGo (328 + (r + 1)) := by
  have key : ∀ r < 7, ∀ L L' o o', (∀ i, (sn r).pos i = 0) → (sn r).reg 0 = dmvStl o (328 + r) →
      (sn r).reg 1 = L →
      (core 2 (revN (gapGraph.rev 0)) (dmvStl o (328 + r)) [L] = (dmvStl o' (328 + (r + 1)), none)) →
      (core 2 (revN (gapGraph.rev 0)) L [dmvStl o (328 + r)] = (L', none)) → L.id = 1 → L'.id = 1 →
      (∀ i, (sn (r + 1)).pos i = 0) ∧ (sn (r + 1)).reg 0 = dmvStl o' (328 + (r + 1)) ∧
      (sn (r + 1)).reg 1 = L' := by
    intro r hr L L' o o' h1 h2 h3 h4 h5 h6 h7
    have hG : (sn r).G = gapGraph := by rw [hsn.graph r (by omega), h0]; rfl
    have hd : gapGraph.degree 0 = 2 := rfl
    obtain ⟨c0, a1, a2, a3⟩ := (hsn.round r (by omega)).step 0
    obtain ⟨c1, b1, b2, b3⟩ := (hsn.round r (by omega)).step 1
    unfold outOf at a2 a3 b2 b3
    rw [gap_co h1 (j := 1) (by decide) a1, h1, hG, hd, h2, h3, h4] at a2 a3
    rw [gap_co h1 (j := 0) (by decide) b1, h1, hG, hd, h2, h3, h5] at b2 b3
    refine ⟨fun i => ?_, a2, ?_⟩
    · match i with
      | 0 => exact a3
      | 1 => exact b3
    · rw [b2, h6, ← h7]
  intro r
  induction r with
  | zero =>
    intro _
    refine key 0 (by omega) (dmvLead 328) _ none none ?_ ?_ ?_ (by rfl) (by rfl) rfl rfl <;> rw [h0]
    · exact fun _ => rfl
    · rfl
    · rfl
  | succ r ih =>
    intro hr
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    refine key (r + 1) hr _ _ _ _ h1 h2 h3 ?_ ?_ rfl rfl
    all_goals
      obtain h | h | h | h | h | h : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
      all_goals subst h; rfl

/-- **`LeadInv` alone is not inductive.**  It holds in `dmvSnap` (`dmv_inv`); a slot can begin with
`dmvSnap`, and after every such slot the leader is on its way with `dep = 1`, while it left the root, and
`LeadInv` fails.  `StepOk` excludes the snapshot, and it is not one of a run (`stepOk_slot`). -/
theorem dmv_breaks : (∀ j, LeadInv dmvSnap 2 j 1) ∧ ¬ StepOk dmvSnap ∧
    (∃ sn, sn 0 = dmvSnap ∧ SlotRun sn 2 328) ∧
    ∀ sn, sn 0 = dmvSnap → SlotRun sn 2 328 →
      ((sn 8).reg 1).claim = 3 ∧ ((sn 8).reg 1).dep = 1 ∧ ∀ j, ¬ LeadInv (sn 8) 2 j 1 := by
  refine ⟨dmv_inv, fun h => ?_, slotRun_exists _ dmv_good rfl (by decide) (by decide), fun sn h0 hsn => ?_⟩
  · exact absurd (StepOk.dmv h (i := 1) rfl rfl : 1 = 0) (by decide)
  obtain ⟨h1, h2, h3⟩ := dmv_rounds h0 hsn 6 (by omega)
  have hG : (sn 7).G = gapGraph := by rw [hsn.graph 7 (by omega), h0]; rfl
  have hd : gapGraph.degree 0 = 2 := rfl
  obtain ⟨c0, a1, a2, -⟩ := (hsn.round 7 (by omega)).step 0
  obtain ⟨c1, b1, b2, -⟩ := (hsn.round 7 (by omega)).step 1
  unfold outOf at a2 b2
  rw [gap_co h1 (j := 1) (by decide) a1, h1, hG, hd, h2, h3] at a2
  rw [gap_co h1 (j := 0) (by decide) b1, h1, hG, hd, h2, h3] at b2
  have e1 : ((sn 8).reg 1).claim = 3 := by rw [b2]; rfl
  have e2 : ((sn 8).reg 1).dep = 1 := by rw [b2]; rfl
  have e3 : ((sn 8).reg 1).mode = .expand := by rw [b2]; rfl
  have e4 : ((sn 8).reg 1).vf = none := by rw [b2]; rfl
  have e5 : (sn 8).role 1 = .lead := by unfold Snap.role; rw [b2]; rfl
  have e6 : ((sn 8).reg 0).two = false := by rw [a2]; rfl
  refine ⟨e1, e2, fun j h => ?_⟩
  obtain ⟨b, w, r, τ, q1, -, -, q4, -, -, -, q8⟩ := h
  have hone : ∀ l x, OwnSite (sn 8) l x → x = (0, false) := by
    rintro l ⟨i, d⟩ ⟨⟨g1, g2⟩, -⟩
    match i with
    | 0 =>
      cases d with
      | false => rfl
      | true => exact absurd (g2 rfl) (by rw [e6]; decide)
    | 1 => exact absurd (e5.symm.trans g1) (by decide)
  rw [e3] at q8
  obtain ⟨-, -, -, -, ⟨pre, v, post, t1, -, t3, -⟩, -⟩ := q8
  rw [ite_eq_left (Or.inl e1), e4] at q4
  obtain ⟨⟨a, rfl, g⟩, -, -, hall, -⟩ := q4
  have hr : r = (0, false) := hone _ _ ((hall r).1 (by simp [Kids.sites]))
  rw [hone _ _ q1, hr] at g
  have hk : kidOf (sn 8) (some ((0, false), none)) (0, false) = none := by simp [kidOf]
  rw [hk] at g
  cases a with
  | node x a b => obtain ⟨p, _, _, g, -⟩ := g; cases g
  | nil =>
    have hv : v ∈ Kids.tour (.node r .nil .nil) := by rw [t1]; simp
    have : v = ⟨r, 0, none⟩ := by simpa [Kids.tour, Kids.walk] using hv
    have h5 := t3.1
    rw [this, e2] at h5
    cases h5
end

section
/-! ## A settled robot that obeys its leader -/

/-- Write the record of the first home (`d = false`) or of the second one. -/
def wr (d : Bool) (f : NodeRec → NodeRec) (a : Reg) : Reg :=
  if d then { a with rec1 := f a.rec1 } else { a with rec0 := f a.rec0 }

/-- What the commands `setf` and `door` write; the other commands write nothing. -/
def recOf (L : Reg) (R : NodeRec) : NodeRec :=
  match L.cmd with
  | .setf => { R with kid := L.a1 }
  | .door => { R with kid := L.a1, door := L.a2 }
  | _ => R

/-- The commands of a leader in the slots of this file. -/
def Says (L : Reg) : Prop := L.cmd = .no ∨ L.cmd = .take ∨ L.cmd = .setf ∨ L.cmd = .door

theorem wr_same (d : Bool) (f : NodeRec → NodeRec) (a : Reg) :
    (wr d f a).role = a.role ∧ (wr d f a).lab = a.lab ∧ (wr d f a).two = a.two ∧ (wr d f a).trip = a.trip ∧
    (wr d f a).here = a.here ∧ (wr d f a).plen = a.plen ∧ (wr d f a).cmd = a.cmd ∧ (wr d f a).N = a.N ∧
    (wr d f a).walk = a.walk ∧ (wr d f a).id = a.id ∧ (wr d f a).transit = a.transit ∧
    (wr d f a).mv = a.mv ∧ (wr d f a).got = a.got ∧ (wr d f a).T = a.T := by
  unfold wr; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem wr_id (d : Bool) {f : NodeRec → NodeRec} (hf : ∀ R, f R = R) (a : Reg) : wr d f a = a := by
  unfold wr; split <;> rw [hf]

theorem wr_wr (d : Bool) {f : NodeRec → NodeRec} (hf : ∀ R, f (f R) = f R) (a : Reg) :
    wr d f (wr d f a) = wr d f a := by
  cases d <;> simp [wr, hf]

theorem wr_mid (d : Bool) (f : NodeRec → NodeRec) (B : Reg) (T r : ℕ) :
    wr d f (midReg B T r) = midReg (wr d f B) T r := by
  cases d <;> rfl

theorem recOf_twice (L : Reg) (R : NodeRec) : recOf L (recOf L R) = recOf L R := by
  unfold recOf; cases L.cmd <;> rfl

theorem recOf_none {L : Reg} (h : L.cmd = .no ∨ L.cmd = .take) (R : NodeRec) : recOf L R = R := by
  unfold recOf; rcases h with h | h <;> rw [h]

theorem applyCmd_wr {a L : Reg} (h : Says L) : applyCmd a L = wr (a.here == 2) (recOf L) a := by
  unfold applyCmd wr recOf setRec recHere
  rcases h with h | h | h | h <;> rw [h] <;> dsimp only <;> split <;> rfl

/-- What a settled robot of the tree `l` sees at its node: `L` is the only one with a command. -/
def Sees (l : ℕ) (L : Reg) (co : List Reg) : Prop :=
  ∀ c ∈ co, c.walk = false ∧ (c.lab = l → c.role = .lead → c = L) ∧
    (c.lab = l → c.role = .stl → c.cmd = .no ∧ c.trip ≠ 1)

theorem quietS_nil (l r : ℕ) (d : Bool) : QuietS l r d [] := fun _ h => (List.not_mem_nil h).elim

theorem sees_find {l : ℕ} {L : Reg} {co : List Reg} (h : Sees l L co) (hL : L.role = .lead) (hl : L.lab = l)
    (hw : L.walk = false) (hs : Says L) {p : Reg → Bool}
    (hp : ∀ c ∈ co, p c = true → c.cmd ≠ .no ∧ c.lab = l ∧ (c.role = .lead ∨ c.role = .stl))
    (hpL : (L.cmd = .setf ∨ L.cmd = .door) → p L = true) (hpt : L.cmd = .take → p L = false)  :
    (co.find? p = some L ∧ L ∈ co) ∨ (co.find? p = none ∧ (L ∈ co → L.cmd = .no ∨ L.cmd = .take)) := by
  cases hf : co.find? p with
  | none =>
    refine Or.inr ⟨rfl, fun hm => ?_⟩
    rw [List.find?_eq_none] at hf
    rcases hs with g | g | g | g
    · exact Or.inl g
    · exact Or.inr g
    · exact absurd (hpL (Or.inl g)) (hf L hm)
    · exact absurd (hpL (Or.inr g)) (hf L hm)
  | some c =>
    have h1 := List.mem_of_find?_eq_some hf
    obtain ⟨h2, h3, h4⟩ := hp c h1 (List.find?_some hf)
    rcases h4 with h4 | h4
    · obtain rfl := (h c h1).2.1 h3 h4
      exact Or.inl ⟨rfl, h1⟩
    · exact absurd ((h c h1).2.2 h3 h4).1 h2

open Classical in
/-- A robot with one home: it writes, and is quiet otherwise. -/
theorem settlerOne_obey {a L : Reg} {co : List Reg} {r T N : ℕ} (hN : a.N = N) (hT : a.T = T) (h : T < L0 N)
    (h1 : a.here = 1) (hs : a.role = .stl) (hc : Sees a.lab L co) (hL : L.role = .lead) (hl : L.lab = a.lab)
    (hw : L.walk = false) (hS : Says L) :
    settlerOne a co r = (if L ∈ co then wr false (recOf L) a else a, none) := by
  have hq : ∀ b ∈ co, b.lab = a.lab → b.role = .stl → b.trip ≠ 1 := fun b hb g1 g2 => ((hc b hb).2.2 g1 g2).2
  unfold settlerOne
  rcases sees_find hc hL hl hw hS (p := fun b => (b.walk || b.role == .lead || b.role == .stl) && b.cmd != .no &&
      b.cmd != .take && b.cmd != .unpair && (b.walk || b.lab == a.lab)) (by
        intro c hm hp
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hp
        obtain ⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩ := hp
        simp only [(hc c hm).1, Bool.false_eq_true, false_or] at q1 q5
        exact ⟨q2, q5, q1⟩) (by
        intro g
        simp only [hw, hL, hl, Bool.and_eq_true]
        rcases g with g | g <;> rw [g] <;> simp) (by intro g; rw [g]; simp) with ⟨g1, g2⟩ | ⟨g1, g2⟩
  · rw [g1]
    dsimp only
    have hp := List.find?_some g1
    simp only [Bool.and_eq_true, bne_iff_ne] at hp
    rw [ite_eq_right (by
      rcases hS with g | g | g | g <;> rw [g] <;> decide), applyCmd_wr hS, h1, ite_eq_left g2]
    have e := wr_same false (recOf L) a
    rw [show ((1 : ℕ) == 2) = false from rfl, ite_eq_right (by rw [e.1, hs]; decide)]
    exact settlerRest_quiet (e.2.2.2.2.2.2.2.1.trans hN) (e.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hT) h
      fun b hb q1 q2 => hq b hb (q1.trans e.2.1) q2
  · rw [g1]
    dsimp only
    rw [settlerRest_quiet hN hT h hq]
    split
    · rename_i g; rw [wr_id false (recOf_none (g2 g))]
    · rfl

/-- The register of a settled robot after it has obeyed: `L` is at its node, or not. -/
def obeyed (p : Prop) [Decidable p] (L : Reg) (B : Reg) (r : ℕ) : Reg :=
  if p ∧ (midReg B 0 r).here ≠ 0 then wr ((midReg B 0 r).here == 2) (recOf L) B else B

theorem obeyed_same (p : Prop) [Decidable p] (L B : Reg) (r : ℕ) :
    ∃ d f, obeyed p L B r = wr d f B := by
  unfold obeyed; split
  · exact ⟨_, _, rfl⟩
  · exact ⟨false, fun R => R, (wr_id _ (fun _ => rfl) _).symm⟩

theorem baseS_wr {N : ℕ} {B : Reg} (h : BaseS N B) (d : Bool) (f : NodeRec → NodeRec) : BaseS N (wr d f B) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases d <;> exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem settler_eq_one {a : Reg} {co : List Reg} {r : ℕ} (h1 : a.two = false) (h2 : a.trip = 0)
    (h3 : a.cmd = .no) : settler a co r = settlerOne a co r := by
  unfold settler
  simp [h1, h2, h3]

theorem settler_eq_two {a : Reg} {co : List Reg} {r : ℕ} (h1 : a.two = true) (h3 : a.cmd = .no) :
    settler a co r = settlerTwo a co r := by
  unfold settler
  simp [h1, h3]

/-- What a robot with two homes hears. -/
def hear (o : Reg) (co : List Reg) : Reg :=
  if o.here == 0 then o else
    match co.find? fun b => (b.role == .lead || b.role == .stl) && b.lab == o.lab &&
        b.cmd != .no && b.cmd != .take && b.cmd != .pair with
    | some b => if b.cmd == .unpair then (if o.here == 2 then { o with trip := 3 } else o)
        else applyCmd o b
    | none => o

theorem hear_nil (o : Reg) : hear o [] = o := by unfold hear; simp

/-- Only what it hears matters. -/
theorem settlerTwo_hear {o o' : Reg} {co : List Reg} {r : ℕ} (h : hear o co = o') (ht : o'.trip ≠ 1) :
    settlerTwo o co r = settlerTwo o' [] r := by
  have e : ∀ o co, settlerTwo o co r = (let a := hear o co
      let a := if r == 4 && a.trip == 1 && a.here == 2 then
          match co.find? fun b => b.role == .stl && b.lab == o.lab && b.trip == 0 with
          | some b => { a with rec1 := b.rec0, trip := 2 }
          | none => { a with trip := 2 }
        else a
      if 1 ≤ r ∧ r ≤ 3 then
        ({ a with here := if r == 3 then 2 else 0 },
          if r - 1 < a.plen then some (outAt a (r - 1)) else none)
      else if 5 ≤ r ∧ r ≤ 7 then
        let p := if r - 5 < a.plen then some (backAt a (r - 5)) else none
        if r == 7 then
          (if a.trip == 3 then { a with here := 1, trip := 0, two := false, rec1 := {}, plen := 0 }
            else { a with here := 1 }, p)
        else ({ a with here := 0 }, p)
      else (a, none)) := fun _ _ => rfl
  have q : (r == 4 && o'.trip == 1 && o'.here == 2) = false := by simp [ht]
  rw [e, e, h, hear_nil]
  dsimp only
  rw [q]
  simp only [Bool.false_eq_true, ite_false]

open Classical in
/-- **One round of a settled robot**, whatever command of this file its leader gives. -/
theorem settler_obey {B L : Reg} {co : List Reg} {r T N : ℕ} (hB : BaseS N B) (h : T < L0 N) (_hr : r < 8)
    (hc : Sees B.lab L co) (hL : L.role = .lead) (hl : L.lab = B.lab) (hw : L.walk = false) (hS : Says L) :
    settler (midReg B T r) co r = settler (midReg (obeyed (L ∈ co) L B r) T r) [] r := by
  obtain ⟨d, f, e⟩ := obeyed_same (L ∈ co) L B r
  have e1 := wr_same d f B
  have hB' := baseS_wr hB d f
  cases h2 : B.two with
  | false =>
    have m : ∀ A : Reg, A.two = false → midReg A T r = { A with T := T } := by
      intro A g; simp [midReg, g]
    have ho : obeyed (L ∈ co) L B r = if L ∈ co then wr false (recOf L) B else B := by
      unfold obeyed
      have : (midReg B 0 r).here = 1 := by simp [midReg, h2, hB.here]
      rw [this]; simp
    have ht : B.trip = 0 := by have := hB.trip; rw [h2] at this; exact this
    have key := settlerOne_obey (a := { B with T := T }) (co := co) (r := r) hB.size rfl h hB.here hB.stl hc hL hl hw hS
    have e2 : (obeyed (L ∈ co) L B r).two = false := by rw [e, e1.2.2.1, h2]
    have key2 : settlerOne { obeyed (L ∈ co) L B r with T := T } [] r = ({ obeyed (L ∈ co) L B r with T := T }, none) := by
      unfold settlerOne
      exact settlerRest_quiet (T := T) (N := N) (by rw [e]; exact hB'.size) rfl h (fun _ g => (List.not_mem_nil g).elim)
    rw [m B h2, m _ e2]
    have e3 : (obeyed (L ∈ co) L B r).trip = 0 := by rw [e, e1.2.2.2.1, ht]
    have e4 : (obeyed (L ∈ co) L B r).cmd = .no := by rw [e, e1.2.2.2.2.2.2.1, hB.cmd]
    rw [settler_eq_one (a := { B with T := T }) h2 ht hB.cmd,
      settler_eq_one (a := { obeyed (L ∈ co) L B r with T := T }) e2 e3 e4, key, key2, ho]
    split <;> rfl
  | true =>
    have h5 : ∀ T', (midReg B T' r).here = hereAt r := by intro T'; simp [midReg, h2]
    have e2 : (obeyed (L ∈ co) L B r).two = true := by rw [e, e1.2.2.1, h2]
    have e4 : (obeyed (L ∈ co) L B r).cmd = .no := by rw [e, e1.2.2.2.2.2.2.1, hB.cmd]
    have h6 : ∀ T', (midReg (obeyed (L ∈ co) L B r) T' r).here = hereAt r := by intro T'; simp [midReg, e2]
    have e3 : (obeyed (L ∈ co) L B r).trip = B.trip := by rw [e, e1.2.2.2.1]
    have ht : ¬ B.trip = 1 := by rcases hB.trip2 h2 with g | g <;> omega
    have key : hear (midReg B T r) co = midReg (obeyed (L ∈ co) L B r) T r := by
      by_cases h0 : hereAt r = 0
      · have : obeyed (L ∈ co) L B r = B := by
          unfold obeyed; rw [ite_eq_right (by rw [h5, h0]; simp)]
        rw [this]
        unfold hear
        rw [ite_eq_left (by rw [h5, h0]; rfl)]
      · have ho : midReg (obeyed (L ∈ co) L B r) T r =
            if L ∈ co then wr (hereAt r == 2) (recOf L) (midReg B T r) else midReg B T r := by
          unfold obeyed
          rw [h5]
          by_cases g : L ∈ co
          · rw [ite_eq_left ⟨g, h0⟩, ite_eq_left g, wr_mid]
          · rw [ite_eq_right fun g' => g g'.1, ite_eq_right g]
        rw [ho]
        unfold hear
        rw [ite_eq_right (by rw [h5]; simpa using h0)]
        rcases sees_find hc hL hl hw hS (p := fun b => (b.role == .lead || b.role == .stl) &&
            b.lab == (midReg B T r).lab && b.cmd != .no && b.cmd != .take && b.cmd != .pair)
            (by
              intro c hm hp
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hp
              exact ⟨hp.1.1.2, hp.1.1.1.2, hp.1.1.1.1⟩) (by
              intro g
              have : (midReg B T r).lab = B.lab := rfl
              simp only [hL, hl, this, Bool.and_eq_true]
              rcases g with g | g <;> rw [g] <;> simp) (by intro g; rw [g]; simp) with ⟨g1, g2⟩ | ⟨g1, g2⟩
        · rw [g1]
          dsimp only
          rw [ite_eq_right (by
            rcases hS with g | g | g | g <;> rw [g] <;> decide), applyCmd_wr hS, h5, ite_eq_left g2]
        · rw [g1]
          dsimp only
          split
          · rename_i g; rw [wr_id _ (recOf_none (g2 g))]
          · rfl
    rw [settler_eq_two (a := midReg B T r) h2 hB.cmd,
      settler_eq_two (a := midReg (obeyed (L ∈ co) L B r) T r) e2 e4]
    exact settlerTwo_hear key (by change (obeyed (L ∈ co) L B r).trip ≠ 1; rw [e3]; exact ht)
end

section
/-! ## One round of a tree whose leader gives a command -/

variable {S₀ S S' : Snap n D k} {N T l r : ℕ} {X : Fin k → Prop} {B B' : Fin k → Reg} {P : Fin k → Fin n}
  {ld : Fin k} {b : Fin n} {L : Reg}

/-- In the tree `l` only the leader `ld` gives a command; it stands at `b` with the register `L`. -/
structure Only (S : Snap n D k) (l : ℕ) (X : Fin k → Prop) (ld : Fin k) (b : Fin n) (L : Reg) : Prop where
  mem : X ld
  reg : S.reg ld = L
  pos : S.pos ld = b
  role : L.role = .lead
  lab : L.lab = l
  cmds : Says L
  others : ∀ i, X i → i ≠ ld → S.role i ≠ .neu → (S.reg i).lab = l →
    (S.reg i).cmd = .no ∧ S.role i ≠ .lead ∧ (S.role i = .stl → (S.reg i).trip ≠ 1)
  take : L.cmd = .take → ∀ i, S.role i = .neu → S.pos i = b → X i

theorem Only.one (h : Only S l X ld b L) (hM : Mid S₀ S l X B P T r) (i : Fin k) (h1 : S.role i = .lead)
    (h2 : (S.reg i).lab = l) : i = ld := by
  by_contra g
  by_cases hi : X i
  · exact (h.others i hi g (by rw [h1]; decide) h2).2.1 h1
  · exact hM.not_lead i hi h1 h2

theorem Only.sees (h : Only S l X ld b L) (hg : ∀ i, Good N T (S.reg i)) (hM : Mid S₀ S l X B P T r)
    (hC : Cast N l X B) {i : Fin k} {co : List Reg} (hco : CoOf S i co) : Sees l L co := by
  intro c hc
  obtain ⟨j, -, -, rfl⟩ := hco.mem.1 hc
  refine ⟨(good_cmd (hg j)).2, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · rw [h.one hM j h2 h1]; exact h.reg
  · by_cases hj : X j
    · have hne : j ≠ ld := by
        intro g; rw [g, h.reg, h.role] at h2; cases h2
      obtain ⟨g1, -, g3⟩ := h.others j hj hne (by unfold Snap.role; rw [h2]; decide) h1
      exact ⟨g1, g3 h2⟩
    · obtain ⟨g1, g2⟩ := hM.of_stl j hj h2 h1
      rw [(hM.stl j hj g1 g2).1]
      exact ⟨(hC.stl j hj g1 g2).cmd, (hC.stl j hj g1 g2).trip_ne⟩

open Classical in
/-- **One round for a settled robot outside `X`.** -/
theorem obey_stl (hR : Round S S') (hG : S.G = S₀.G) (hg : ∀ i, Good N T (S.reg i)) (h1 : G0 N ≤ T)
    (h2 : T + 1 < L0 N) (hr : T % 8 = r) (hM : Mid S₀ S l X B P T r) (hC : Cast N l X B)
    (hO : Only S l X ld b L) (i : Fin k) (hX : ¬ X i) (h3 : (B i).role = .stl) (h4 : (B i).lab = l)
    (hB : B' i = obeyed (midPos S₀ (B i) (P i) r = b) L (B i) r) :
    S'.reg i = (if r = 7 then { endReg (B' i) with T := T + 1 } else midReg (B' i) (T + 1) (r + 1)) ∧
      S'.pos i = midPos S₀ (B' i) (P i) (r + 1) := by
  obtain ⟨co, hco, hreg, hpos⟩ := hR.step i
  have hc := hco.good hg
  obtain ⟨h5, h6⟩ := hM.stl i hX h3 h4
  have hb := hC.stl i hX h3 h4
  have hstl : (S.reg i).role = .stl := by rw [h5]; exact h3
  have hr8 : r < 8 := by omega
  have hwalk : L.walk = false := by rw [← hO.reg]; exact (good_cmd (hg ld)).2
  have hmem : (L ∈ co) ↔ midPos S₀ (B i) (P i) r = b := by
    rw [hco.mem, ← h6]
    constructor
    · rintro ⟨j, -, g2, g3⟩
      have : j = ld := hO.one hM j (by unfold Snap.role; rw [g3]; exact hO.role) (by rw [g3]; exact hO.lab)
      rw [← g2, this]; exact hO.pos
    · intro g
      exact ⟨ld, fun e => hX (e ▸ hO.mem), hO.pos.trans g.symm, hO.reg⟩
  unfold outOf at hreg hpos
  have hs := settler_obey (r := r) (T := T) hb (by omega) hr8 (by rw [h4]; exact hO.sees hg hM hC hco) hO.role
    (hO.lab.trans h4.symm) hwalk hO.cmds
  have e : obeyed (L ∈ co) L (B i) r = B' i := by
    rw [hB]; unfold obeyed; simp only [hmem]
  rw [e] at hs
  rw [core_stl ((hg i).stl hstl) hc h1 h2, hr, h5, hs] at hreg hpos
  obtain ⟨d, f, e'⟩ := obeyed_same (midPos S₀ (B i) (P i) r = b) L (B i) r
  rw [← hB] at e'
  have hb' : BaseS N (B' i) := by rw [e']; exact baseS_wr hb d f
  have hid : (midReg (B i) T r).id = (midReg (B' i) T r).id := by
    change (B i).id = (B' i).id; rw [e', (wr_same d f (B i)).2.2.2.2.2.2.2.2.2.1]
  rw [hid] at hreg
  have h3' : (B' i).role = .stl := hb'.stl
  have hp : midPos S₀ (B i) (P i) r = midPos S₀ (B' i) (P i) r := by
    rw [e']
    have hx : ∀ v, tripPos S₀ (wr d f (B i)) v r = tripPos S₀ (B i) v r := by
      intro v
      have : ∀ r, tripPort (wr d f (B i)) r = tripPort (B i) r := by intro r; cases d <;> rfl
      generalize r = q
      induction q with
      | zero => rfl
      | succ q ih => simp only [tripPos, ih, this]
    unfold midPos
    rw [(wr_same d f (B i)).2.2.1, hx]
  rw [hp] at h6
  cases htw : (B' i).two with
  | true =>
    rw [settler_two hb' htw hr8 (quietS_nil _ _ _)] at hreg hpos
    constructor
    · rw [hreg]
      unfold endReg
      by_cases h7 : r = 7
      · by_cases h8 : (B' i).trip = 3
        · simp only [h7, h8, htw, h3', and_self, ite_true]; rfl
        · rw [ite_eq_right (fun h => h8 h.2), ite_eq_left h7, ite_eq_right (fun h => h8 h.2.2), h7]
          exact midReg_end hb'.here T (T + 1)
      · simp only [h7, false_and, ite_false]; rfl
    · rw [hpos, h6, goTo_congr hG]
      simp only [midPos, htw, ite_true]
      rfl
  | false =>
    have h7 : midReg (B' i) T r = { B' i with T := T } := by simp [midReg, htw]
    rw [h7] at hreg hpos
    rw [settler_one (a := { B' i with T := T }) (T := T) (N := N) hb'.size rfl (by omega) htw
      (by have := hb'.trip; rw [htw] at this; exact this) h3' (quietS_nil _ _ _)] at hreg hpos
    have h8 : (({ B' i with T := T } : Reg).cmd != .no) = false := by simp [hb'.cmd]
    rw [h8] at hreg
    constructor
    · rw [hreg]
      unfold endReg midReg
      simp only [htw, Bool.false_eq_true, false_and, and_false, ite_false, Bool.false_and, ite_self]
    · rw [hpos, h6]
      simp only [midPos, htw, Bool.false_eq_true, ite_false]
      rfl

theorem obeyed_role (p : Prop) [Decidable p] (L B : Reg) (r : ℕ) :
    (obeyed p L B r).role = B.role ∧ (obeyed p L B r).lab = B.lab := by
  obtain ⟨d, f, e⟩ := obeyed_same p L B r
  rw [e]; exact ⟨(wr_same d f B).1, (wr_same d f B).2.1⟩

/-- The labels after a round. -/
theorem obey_back (hR : Round S S') (hg : ∀ i, Good N T (S.reg i)) (h1 : G0 N ≤ T)
    (h2 : T + 1 < L0 N) (hM : Mid S₀ S l X B P T r) (hO : Only S l X ld b L) (i : Fin k)
    (hX : ¬ X i) (h3 : S'.role i ≠ .neu) (h4 : (S'.reg i).lab = l) :
    (B i).lab = l ∧ ((B i).role = .stl ∨ (B i).role = .free) := by
  obtain ⟨-, -, -, h5, h6⟩ := round_good hR hg h1 h2 i
  by_cases h7 : S.role i = .neu
  · exfalso
    rcases h6 h7 with ⟨h8, -⟩ | ⟨m, h8, h9, h9', -, h10⟩
    · unfold Snap.role at h3 h7; rw [h8] at h3; exact h3 h7
    · rw [h10] at h4
      have h11 : (S.reg m).lab = l := h4
      have := hO.one hM m h8 h11
      subst this
      rw [hO.reg] at h9
      exact hX (hO.take h9 i h7 (h9'.symm.trans hO.pos))
  · exact hM.back i hX h7 ((h5 h7).2.symm.trans h4)

open Classical in
/-- **One of the rounds 0 to 6** for the robots outside `X`. -/
theorem obey_mid (hR : Round S S') (hG : S.G = S₀.G) (hg : ∀ i, Good N T (S.reg i)) (h1 : G0 N ≤ T)
    (h2 : T + 1 < L0 N) (hr : T % 8 = r) (hr7 : r < 7) (hM : Mid S₀ S l X B P T r) (hC : Cast N l X B)
    (hO : Only S l X ld b L)
    (hB : ∀ i, ¬ X i → (B i).role = .stl → (B i).lab = l →
      B' i = obeyed (midPos S₀ (B i) (P i) r = b) L (B i) r)
    (hB2 : ∀ i, ((B i).role ≠ .stl ∨ (B i).lab ≠ l) → B' i = B i) :
    Mid S₀ S' l X B' P (T + 1) (r + 1) ∧ Cast N l X B' := by
  have hrole : ∀ i, ¬ X i → (B' i).role = (B i).role ∧ (B' i).lab = (B i).lab := by
    intro i hX
    by_cases g : (B i).role = .stl ∧ (B i).lab = l
    · rw [hB i hX g.1 g.2]; exact obeyed_role _ _ _ _
    · rw [hB2 i (by tauto)]; exact ⟨rfl, rfl⟩
  refine ⟨⟨fun i hX h3 h4 => ?_, fun i hX h3 h4 => ?_, fun i hX h3 h4 => ?_⟩, ⟨fun i hX h3 h4 => ?_,
    fun i hX h3 h4 => ?_⟩⟩
  · obtain ⟨e1, e2⟩ := hrole i hX
    have h := obey_stl hR hG hg h1 h2 hr hM hC hO i hX (e1.symm.trans h3) (e2.symm.trans h4)
      (hB i hX (e1.symm.trans h3) (e2.symm.trans h4))
    rw [ite_eq_right (by omega)] at h
    exact h
  · obtain ⟨e1, e2⟩ := hrole i hX
    rw [e1] at h3; rw [e2] at h4
    rw [hB2 i (Or.inl (by rw [h3]; decide))]
    obtain ⟨co, hco, hreg, hpos⟩ := hR.step i
    have hc := hco.good hg
    obtain ⟨h5, h6⟩ := hM.free i hX h3 h4
    obtain ⟨hb1, hb2, hb3⟩ := hC.free i hX h3 h4
    have hfr : (S.reg i).role = .free := by rw [h5]; exact h3
    unfold outOf at hreg hpos
    rw [core_free ((hg i).free hfr) hc h1 h2, hr, h5] at hreg hpos
    rw [free_quiet (o := { B i with T := T }) hb1 hb2 hb3 hr7 (fun b hb => (good_cmd (hc b hb)).2)
      (fun c hc' h7 h8 h9 => by
        obtain ⟨j, -, -, rfl⟩ := hco.mem.1 hc'
        have := hO.one hM j h7 (h8.trans h4)
        subst this
        rw [hO.reg] at h9
        rcases hO.cmds with g | g | g | g <;> rw [g] at h9 <;> cases h9)] at hreg hpos
    exact ⟨hreg, hpos.trans h6⟩
  · obtain ⟨g1, g2⟩ := obey_back hR hg h1 h2 hM hO i hX h3 h4
    obtain ⟨e1, e2⟩ := hrole i hX
    rw [e1, e2]; exact ⟨g1, g2⟩
  · obtain ⟨e1, e2⟩ := hrole i hX
    rw [e1] at h3; rw [e2] at h4
    rw [hB i hX h3 h4]
    obtain ⟨d, f, e⟩ := obeyed_same (midPos S₀ (B i) (P i) r = b) L (B i) r
    rw [e]; exact baseS_wr (hC.stl i hX h3 h4) d f
  · obtain ⟨e1, e2⟩ := hrole i hX
    rw [e1] at h3; rw [e2] at h4
    rw [hB2 i (Or.inl (by rw [h3]; decide))]
    exact hC.free i hX h3 h4
end

section
/-! ## The snapshot with the record that the leader changes -/

/-- `S` after the settled robot of the site `w` has written `f` in the record of this home. -/
def put (S : Snap n D k) (w : Site k) (f : NodeRec → NodeRec) : Snap n D k :=
  { S with reg := fun i => if i = w.1 then wr w.2 f (S.reg i) else S.reg i }

variable {S S' : Snap n D k} {w : Site k} {f : NodeRec → NodeRec} {N T l : ℕ} {ld : Fin k} {b : Fin n}

theorem put_ne {i : Fin k} (h : i ≠ w.1) : (put S w f).reg i = S.reg i := ite_eq_right h
theorem put_eq : (put S w f).reg w.1 = wr w.2 f (S.reg w.1) := ite_eq_left rfl

theorem put_wr (i : Fin k) : ∃ d g, (put S w f).reg i = wr d g (S.reg i) := by
  by_cases h : i = w.1
  · exact ⟨w.2, f, by rw [h]; exact put_eq⟩
  · exact ⟨false, fun R => R, by rw [wr_id _ fun _ => rfl]; exact put_ne h⟩

theorem put_role (i : Fin k) : (put S w f).role i = S.role i := by
  obtain ⟨d, g, e⟩ := put_wr (S := S) (w := w) (f := f) i
  unfold Snap.role; rw [e]; exact (wr_same d g _).1

theorem put_lab (i : Fin k) : ((put S w f).reg i).lab = (S.reg i).lab := by
  obtain ⟨d, g, e⟩ := put_wr (S := S) (w := w) (f := f) i
  rw [e]; exact (wr_same d g _).2.1

theorem put_isSite (x : Site k) : IsSite (put S w f) x ↔ IsSite S x := by
  obtain ⟨d, g, e⟩ := put_wr (S := S) (w := w) (f := f) x.1
  unfold IsSite
  rw [put_role, e, (wr_same d g _).2.2.1]

theorem put_ownSite (x : Site k) : OwnSite (put S w f) l x ↔ OwnSite S l x := by
  unfold OwnSite; rw [put_isSite, put_lab]

theorem put_pathEnd (v : Fin n) (m : List ℕ) : pathEnd (put S w f) v m = pathEnd S v m :=
  pathEnd_congr (S := S) (S' := put S w f) rfl m v

theorem put_sitePos (x : Site k) : sitePos (put S w f) x = sitePos S x := by
  obtain ⟨d, g, e⟩ := put_wr (S := S) (w := w) (f := f) x.1
  unfold sitePos
  rw [e]
  have : outs (wr d g (S.reg x.1)) = outs (S.reg x.1) := by cases d <;> rfl
  rw [this, put_pathEnd]
  rfl

theorem put_siteRec (x : Site k) : siteRec (put S w f) x = if x = w then f (siteRec S w) else siteRec S x := by
  obtain ⟨i, d⟩ := x
  obtain ⟨m, e⟩ := w
  unfold siteRec
  by_cases h : i = m
  · subst h
    have : (put S (i, e) f).reg i = wr e f (S.reg i) := put_eq (w := (i, e))
    dsimp only at this ⊢
    rw [this]
    cases d <;> cases e <;> simp [wr]
  · have g : ¬ ((i, d) : Site k) = (m, e) := fun g => h (congrArg Prod.fst g)
    rw [show ((put S (m, e) f).reg (i, d).1) = S.reg i from put_ne (w := (m, e)) h,
      ite_eq_right g]

theorem put_own (v : Fin n) : Own (put S w f) l v ↔ Own S l v := by
  unfold Own; simp only [put_ownSite, put_sitePos]

theorem put_foreign (v : Fin n) : Foreign (put S w f) l v ↔ Foreign S l v := by
  unfold Foreign; simp only [put_isSite, put_lab, put_sitePos]

theorem put_mate (i : Fin k) : Mate (put S w f) ld i ↔ Mate S ld i := by
  obtain ⟨d, g, e⟩ := put_wr (S := S) (w := w) (f := f) i
  unfold Mate mate
  rw [e, (wr_same d g _).1, (wr_same d g _).2.1, (wr_same d g _).2.2.2.2.2.2.2.2.2.2.1, put_lab]

theorem put_crew : crew (put S w f) l = crew S l :=
  crew_congr fun i => by rw [put_role, put_lab]

theorem treeAt_put (h : TreeAt S N T l ld) : TreeAt (put S w f) N T l ld := by
  refine ⟨(put_role ld).trans h.lead, (put_lab ld).trans h.lab, fun i h1 h2 => h.only i ((put_role i).symm.trans h1)
    ((put_lab i).symm.trans h2), fun i h1 => ?_, fun i h1 => ?_, fun i h1 => ?_, fun i h1 => ?_,
    fun x y v h1 h2 h3 h4 => h.apart x y v ((put_isSite x).1 h1) ((put_isSite y).1 h2)
      ((put_sitePos x).symm.trans h3) ((put_sitePos y).symm.trans h4), fun i j h1 => h.ids i j ?_⟩
  · obtain ⟨d, g, e⟩ := put_wr (S := S) (w := w) (f := f) i
    have := h.rest i (by rw [put_role] at h1; exact h1)
    rw [e]; cases d <;> exact this
  · obtain ⟨d, g, e⟩ := put_wr (S := S) (w := w) (f := f) i
    have := h.rest2 i (by rw [put_role] at h1; exact h1)
    rw [e]; cases d <;> exact this
  · obtain ⟨d, g, e⟩ := put_wr (S := S) (w := w) (f := f) i
    have := h.home i (by rw [put_role] at h1; exact h1)
    rw [e]; cases d <;> exact this
  · obtain ⟨u, g1, g2⟩ := h.paths i ((put_isSite _).1 h1)
    obtain ⟨d, g, e⟩ := put_wr (S := S) (w := w) (f := f) i
    refine ⟨u, (put_sitePos _).trans g1, ?_⟩
    rw [e, put_pathEnd]
    have : backs (wr d g (S.reg i)) = backs (S.reg i) := by cases d <;> rfl
    rw [this]; exact g2
  · obtain ⟨d, g, e⟩ := put_wr (S := S) (w := w) (f := f) i
    obtain ⟨d', g', e'⟩ := put_wr (S := S) (w := w) (f := f) j
    rw [e, e', (wr_same d g _).2.2.2.2.2.2.2.2.2.1, (wr_same d' g' _).2.2.2.2.2.2.2.2.2.1] at h1
    exact h1

/-- A step from the changed snapshot is a step from the old one. -/
theorem siteStep_put (h : SyncLinearCover.SiteStep (put S w f) S' l) : SyncLinearCover.SiteStep S S' l := by
  refine ⟨fun x v h1 h2 => h.keep x v ((put_ownSite x).2 h1) ((put_sitePos x).trans h2), fun y v h1 h2 =>
    (h.new y v h1 h2).imp (put_own v).1 id, h.inj, fun i h1 h2 h3 => h.taken i ((put_role i).trans h1) h2 h3,
    h.still, h.home, h.paths⟩

/-- **The end of a slot in which one record was changed**: a step from the changed snapshot, as in the
modes that change no site, is a step from the old one. -/
theorem treeStep_put {j : ℕ} (hA : TreeAt S N T l ld) (hl : l = (S.reg ld).lab) (hG : S'.G = S.G)
    (hN : TreeNext (put S w f) S' N j ld) : SyncLinearCover.TreeStep S S' N j ld := by
  have hA' := treeAt_put (w := w) (f := f) hA
  subst hl
  have hl : ((put S w f).reg ld).lab = (S.reg ld).lab := put_lab ld
  obtain ⟨⟨σ, hM⟩, h1, h2, h3, h4⟩ := hN
  rw [hl] at hM h1 h2 h3 h4
  refine ⟨siteStep_put (SyncLinearCover.siteStep_of_moved hA'.apart hM (fun i g1 g2 => ((h1 i).1 ⟨g1, g2⟩).1) h2
    (fun i g1 g2 => (h3 i g1 g2).1) fun i hi => ?_), fun hF => h4 fun u hu => hF u ((put_foreign u).1 hu)⟩
  obtain ⟨T, g1, g2⟩ := (h3 i hi.1.1 hi.2).2 (hi.1.2 rfl)
  obtain ⟨g3, -, g4⟩ := site_same (l := (S.reg ld).lab) (S := put S w f) hG g1 g2 true
  obtain ⟨u, q1, q2⟩ := hA'.paths i (g3.1 hi).1
  refine ⟨u, g4.trans q1, ?_⟩
  rw [pathEnd_congr (S := put S w f) hG, g2, g1]; exact q2
end

section
/-! ## The rounds of a slot in which the leader gives a command at `b` -/

variable {sn : ℕ → Snap n D k} {N T₀ l r : ℕ} {ld : Fin k} {B B' : Fin k → Reg} {P : Fin k → Fin n}
  {b : Fin n} {Y Y' : Reg} {w : Site k} {f : NodeRec → NodeRec} {S : Snap n D k} {T : ℕ}

open Classical in
/-- One of the rounds 0 to 6 with a command of the leader, which does not move. -/
theorem cmd_round (hsn : SlotRun sn N T₀) (hr : r < 7)
    (h : St (sn 0) (sn r) l ld B P b (T₀ + r) r Y) (hC : Cast N l (· = ld) B)
    (hrole : Y.role = .lead) (hcmd : Says Y) (hnt : Y.cmd ≠ .take) (hlab : Y'.lab = l) (hid : Y'.id = Y.id)
    (hY : ∀ co, CoOf (sn r) ld co →
      leader ((sn 0).G.degree b) (revN ((sn 0).G.rev b)) { Y with T := T₀ + r } co r =
      ({ Y' with T := T₀ + r }, none))
    (hB : ∀ i, i ≠ ld → (B i).role = .stl → (B i).lab = l →
      B' i = obeyed (midPos (sn 0) (B i) (P i) r = b) Y (B i) r)
    (hB2 : ∀ i, ((B i).role ≠ .stl ∨ (B i).lab ≠ l) → B' i = B i) :
    St (sn 0) (sn (r + 1)) l ld B' P b (T₀ + (r + 1)) (r + 1) Y' ∧ Cast N l (· = ld) B' := by
  have h1 := hsn.lo
  have h2 := hsn.hi
  have h3 := hsn.div
  have hg := hsn.goods r (by omega)
  have hr' : (T₀ + r) % 8 = r := by omega
  have hR := hsn.round r (by omega)
  have hO : Only (sn r) l (· = ld) ld b { Y with T := T₀ + r } :=
    ⟨rfl, h.reg, h.pos, hrole, h.lab, hcmd, fun i hi hne => absurd hi hne, fun g => absurd g hnt⟩
  obtain ⟨m1, m2⟩ := obey_mid (T := T₀ + r) (B' := B') hR (hsn.graph r (by omega)) hg (by omega) (by omega) hr' hr
    h.mid hC hO hB hB2
  refine ⟨⟨m1, ?_, ?_, hlab⟩, m2⟩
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

/-- The rounds in which the settled robot of the site `w` is at its node. -/
def Hit (S : Snap n D k) (w : Site k) (r : ℕ) : Prop :=
  if w.2 = true then r = 4 ∨ r = 5 else r ≤ 1 ∨ (S.reg w.1).two = false

theorem hereAt_cases (r : ℕ) (hr : r < 8) (h : hereAt r ≠ 0) :
    (r ≤ 1 ∧ hereAt r = 1) ∨ ((r = 4 ∨ r = 5) ∧ hereAt r = 2) := by
  interval_cases r <;> simp [hereAt] at h ⊢

/-- Who is at one of its homes and at `b`, is there at the site `w` of `b`. -/
theorem hit_of (h : TreeOk S N T l ld b) (hw : IsSite S w) (hp : sitePos S w = some b) (hr : r < 8)
    {i : Fin k} (h1 : (S.reg i).role = .stl) (h2 : midPos S (S.reg i) (S.pos i) r = b)
    (h3 : (midReg (S.reg i) 0 r).here ≠ 0) :
    i = w.1 ∧ ((midReg (S.reg i) 0 r).here == 2) = w.2 ∧ Hit S w r := by
  have first : S.pos i = b → (midReg (S.reg i) 0 r).here = 1 → (r ≤ 1 ∨ (S.reg i).two = false) →
      i = w.1 ∧ ((midReg (S.reg i) 0 r).here == 2) = w.2 ∧ Hit S w r := by
    intro g1 g2 g3
    have := h.apart (i, false) w b ⟨h1, fun g => by cases g⟩ hw (by rw [← g1]; rfl) hp
    subst this
    exact ⟨rfl, by rw [g2]; rfl, by unfold Hit; simpa using g3⟩
  cases htw : (S.reg i).two with
  | false =>
    refine first (by rw [← h2]; simp [midPos, htw]) ?_ (Or.inr htw)
    have := (h.home i h1).1
    simp [midReg, htw, this]
  | true =>
    have e : (midReg (S.reg i) 0 r).here = hereAt r := by simp [midReg, htw]
    rw [e] at h3
    rcases hereAt_cases r hr h3 with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · refine first ?_ (e.trans g2) (Or.inl g1)
      rw [← h2]
      obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
      all_goals simp only [midPos, htw, ite_true]; rfl
    · have g3 := h.mid_pos i h1 r g1
      rw [h2, htw] at g3
      have := h.apart (i, true) w b ⟨h1, fun _ => htw⟩ hw g3 hp
      subst this
      exact ⟨rfl, by rw [e, g2]; rfl, by unfold Hit; simpa using g1⟩

/-- In these rounds it is there. -/
theorem hit_there (h : TreeOk S N T l ld b) (hw : IsSite S w) (hp : sitePos S w = some b) (hr : Hit S w r) :
    midPos S (S.reg w.1) (S.pos w.1) r = b ∧ (midReg (S.reg w.1) 0 r).here ≠ 0 := by
  obtain ⟨i, d⟩ := w
  unfold Hit at hr
  cases d with
  | true =>
    simp only [ite_true] at hr
    have h2 : (S.reg i).two = true := hw.2 rfl
    have := h.mid_pos i hw.1 r hr
    rw [h2] at this
    refine ⟨Option.some.inj (this.symm.trans hp), ?_⟩
    rcases hr with rfl | rfl <;> simp [midReg, h2, hereAt]
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hr
    have hb : S.pos i = b := Option.some.inj hp
    cases htw : (S.reg i).two with
    | false =>
      have := (h.home i hw.1).1
      exact ⟨by simp [midPos, htw, hb], by simp [midReg, htw, this]⟩
    | true =>
      rw [htw] at hr
      obtain rfl | rfl : r = 0 ∨ r = 1 := by rcases hr with g | g; omega; cases g
      all_goals
        refine ⟨?_, by simp [midReg, htw, hereAt]⟩
        rw [← hb]; simp only [midPos, htw, ite_true]; rfl

/-- The registers before (`q = false`) and after the change of the record. -/
def regs (S : Snap n D k) (w : Site k) (f : NodeRec → NodeRec) (q : Bool) : Fin k → Reg :=
  if q then (put S w f).reg else S.reg

theorem regs_wr (q : Bool) (i : Fin k) : ∃ d g, regs S w f q i = wr d g (S.reg i) := by
  cases q
  · exact ⟨false, fun R => R, (wr_id _ (fun _ => rfl) _).symm⟩
  · exact put_wr i

theorem midPos_wr (S : Snap n D k) (d : Bool) (g : NodeRec → NodeRec) (A : Reg) (v : Fin n) (r : ℕ) :
    midPos S (wr d g A) v r = midPos S A v r := by
  have hx : tripPos S (wr d g A) v r = tripPos S A v r := by
    have : ∀ r, tripPort (wr d g A) r = tripPort A r := by intro r; cases d <;> rfl
    induction r with
    | zero => rfl
    | succ q ih => simp only [tripPos, ih, this]
  unfold midPos
  rw [(wr_same d g A).2.2.1, hx]

theorem midHere_wr (d : Bool) (g : NodeRec → NodeRec) (A : Reg) (r : ℕ) :
    (midReg (wr d g A) 0 r).here = (midReg A 0 r).here := by
  cases d <;> rfl

open Classical in
/-- **What the tree obeys**: `f` is written in the record of `w`, and nothing else happens. -/
theorem regs_obey (h : TreeOk S N T l ld b) (hw : OwnSite S l w) (hp : sitePos S w = some b) (hr : r < 8)
    {L : Reg} (hf : recOf L = f) {q q' : Bool} (h1 : q = true → q' = true) (h2 : Hit S w r → q' = true)
    (h3 : q' = true → q = true ∨ Hit S w r) (i : Fin k) (hi : (S.reg i).role = .stl) :
    regs S w f q' i = obeyed (midPos S (regs S w f q i) (S.pos i) r = b) L (regs S w f q i) r := by
  have hff : ∀ R, f (f R) = f R := by rw [← hf]; exact recOf_twice L
  obtain ⟨d, g, e⟩ := regs_wr (S := S) (w := w) (f := f) q i
  have e1 : midPos S (regs S w f q i) (S.pos i) r = midPos S (S.reg i) (S.pos i) r := by rw [e, midPos_wr]
  have e2 : (midReg (regs S w f q i) 0 r).here = (midReg (S.reg i) 0 r).here := by rw [e, midHere_wr]
  unfold obeyed
  rw [e1, e2, hf]
  by_cases c : midPos S (S.reg i) (S.pos i) r = b ∧ (midReg (S.reg i) 0 r).here ≠ 0
  · obtain ⟨c1, c2, c3⟩ := hit_of h hw.1 hp hr hi c.1 c.2
    rw [ite_eq_left c, c2, h2 c3, c1]
    cases q
    · exact put_eq
    · change (put S w f).reg w.1 = wr w.2 f ((put S w f).reg w.1)
      rw [put_eq, wr_wr _ hff]
  · rw [ite_eq_right c]
    by_cases hi' : i = w.1
    · have : ¬ Hit S w r := fun g => c (by rw [hi']; exact hit_there h hw.1 hp g)
      have : q' = q := by
        cases q' with
        | true => exact ((h3 rfl).resolve_right this).symm
        | false => cases q with
          | false => rfl
          | true => exact h1 rfl
      rw [this]
    · have : ∀ q, regs S w f q i = S.reg i := by
        intro q; cases q
        · rfl
        · exact put_ne hi'
      rw [this, this]

theorem regs_role (q : Bool) (i : Fin k) : (regs S w f q i).role = (S.reg i).role ∧
    (regs S w f q i).lab = (S.reg i).lab := by
  obtain ⟨d, g, e⟩ := regs_wr (S := S) (w := w) (f := f) q i
  rw [e]; exact ⟨(wr_same d g _).1, (wr_same d g _).2.1⟩

theorem regs_cast (h : Cast N l (· = ld) S.reg) (q : Bool) : Cast N l (· = ld) (regs S w f q) := by
  refine ⟨fun i hi h1 h2 => ?_, fun i hi h1 h2 => ?_⟩
  · rw [(regs_role q i).1] at h1; rw [(regs_role q i).2] at h2
    obtain ⟨d, g, e⟩ := regs_wr (S := S) (w := w) (f := f) q i
    rw [e]; exact baseS_wr (h.stl i hi h1 h2) d g
  · rw [(regs_role q i).1] at h1; rw [(regs_role q i).2] at h2
    obtain ⟨d, g, e⟩ := regs_wr (S := S) (w := w) (f := f) q i
    rw [e]
    obtain ⟨g1, g2, g3⟩ := h.free i hi h1 h2
    cases d <;> exact ⟨g1, g2, g3⟩

theorem regs_free (hw : IsSite S w) (q : Bool) {i : Fin k} (h : (S.reg i).role ≠ .stl) :
    regs S w f q i = S.reg i := by
  cases q
  · rfl
  · exact put_ne fun e => h (by rw [e]; exact hw.1)

/-- One round with the command. -/
theorem trace_round (hsn : SlotRun sn N T₀) (h0 : TreeOk (sn 0) N T₀ l ld b) (hw : OwnSite (sn 0) l w)
    (hp : sitePos (sn 0) w = some b) (hr : r < 7) {q q' : Bool}
    (h : St (sn 0) (sn r) l ld (regs (sn 0) w f q) (sn 0).pos b (T₀ + r) r Y)
    (hrole : Y.role = .lead) (hcmd : Says Y) (hnt : Y.cmd ≠ .take) (hf : recOf Y = f)
    (hlab : Y'.lab = l) (hid : Y'.id = Y.id)
    (hY : ∀ co, CoOf (sn r) ld co →
      leader ((sn 0).G.degree b) (revN ((sn 0).G.rev b)) { Y with T := T₀ + r } co r =
      ({ Y' with T := T₀ + r }, none))
    (h1 : q = true → q' = true) (h2 : Hit (sn 0) w r → q' = true) (h3 : q' = true → q = true ∨ Hit (sn 0) w r) :
    St (sn 0) (sn (r + 1)) l ld (regs (sn 0) w f q') (sn 0).pos b (T₀ + (r + 1)) (r + 1) Y' := by
  refine (cmd_round hsn hr h (regs_cast h0.cast q) hrole hcmd hnt hlab hid hY (fun i hi g1 g2 => ?_)
    fun i g => ?_).1
  · rw [(regs_role q i).1] at g1
    exact regs_obey h0 hw hp (by omega) hf h1 h2 h3 i g1
  · rw [(regs_role q i).1, (regs_role q i).2] at g
    by_cases g1 : ((sn 0).reg i).role = .stl
    · have : i ≠ w.1 := by
        intro e; rw [e] at g g1
        rcases g with g | g
        · exact g g1
        · exact g hw.2
      have e : ∀ q, regs (sn 0) w f q i = (sn 0).reg i := by
        intro q; cases q
        · rfl
        · exact put_ne this
      rw [e, e]
    · rw [regs_free hw.1 q' g1, regs_free hw.1 q g1]
end

section
/-! ## The same tree in two snapshots -/

variable {S S' : Snap n D k} {l : ℕ} {fix fix' : Option (Site k × Option ℕ)} {door door' : Prop} {r : Site k}
  {τ : Kids (Site k)}

theorem rep_congr (hG : S'.G = S.G) (F : Kids (Site k)) : ∀ y o,
    (∀ x, x = y ∨ x ∈ F.sites → sitePos S' x = sitePos S x ∧ (siteRec S' x).par = (siteRec S x).par ∧
      (siteRec S' x).sib = (siteRec S x).sib ∧ kidOf S' fix' x = kidOf S fix x) →
    Rep S fix y o F → Rep S' fix' y o F := by
  induction F with
  | nil => intro y o _ h; exact h
  | node x a b iha ihb =>
    intro y o hs h
    obtain ⟨p, v, u, h1, h2, h3, h4, h5, h6, h7⟩ := h
    obtain ⟨gy1, -, -, -⟩ := hs y (Or.inl rfl)
    obtain ⟨gx1, gx2, gx3, gx4⟩ := hs x (Or.inr (by simp [Kids.sites]))
    refine ⟨p, v, u, h1, gy1.trans h2, (hop_congr hG v p).trans h3, gx1.trans h4, by rw [gx2, hG]; exact h5, ?_, ?_⟩
    · rw [gx4]
      exact iha x _ (fun z hz => hs z (Or.inr (by
        rcases hz with rfl | hz <;> simp [Kids.sites, *]))) h6
    · rw [gx3]
      exact ihb y _ (fun z hz => hs z (by
        rcases hz with rfl | hz
        · exact Or.inl rfl
        · exact Or.inr (by simp [Kids.sites, hz]))) h7

/-- **`TreeInv` in a snapshot with the same sites and pointers**, but for the first children, which `fix`
and `fix'` give, and the door. -/
theorem treeInv_congr (hG : S'.G = S.G) (ho : ∀ x, OwnSite S' l x ↔ OwnSite S l x)
    (hs : ∀ x, OwnSite S l x → sitePos S' x = sitePos S x ∧ (siteRec S' x).par = (siteRec S x).par ∧
      (siteRec S' x).sib = (siteRec S x).sib ∧ (siteRec S' x).root = (siteRec S x).root ∧
      (siteRec S' x).link = (siteRec S x).link ∧ (siteRec S' x).lsib = (siteRec S x).lsib ∧
      (siteRec S' x).minIn = (siteRec S x).minIn ∧ kidOf S' fix' x = kidOf S fix x)
    (hd : door' → ∃ x v p u, OwnSite S' l x ∧ sitePos S' x = some v ∧ (siteRec S' x).door = some p ∧
      S'.hop v p = some u ∧ Foreign S' l u ∧ ∀ y, OwnSite S' l y → (siteRec S' y).door ≠ none → y = x)
    (hn : ¬ door' → ∀ x, OwnSite S' l x → (siteRec S' x).door = none)
    (hT : TreeInv S l fix door r τ) : TreeInv S' l fix' door' r τ := by
  obtain ⟨a, ha, hrep⟩ := hT.shape
  have hin : ∀ x, x = r ∨ x ∈ a.sites → OwnSite S l x := by
    intro x hx; refine (hT.all x).1 ?_; rw [ha]; simpa [Kids.sites] using hx
  have hr := hin r (Or.inl rfl)
  obtain ⟨-, r1, r2, r3, -, -, -, r4⟩ := hs r hr
  refine ⟨⟨a, ha, ?_⟩, by rw [r1, r2, r3]; exact hT.rootRec, fun x h1 h2 => ?_, fun x => (hT.all x).trans (ho x).symm,
    hT.nodup, fun x h1 => ?_, hd, hn⟩
  · rw [r4]
    refine rep_congr hG a r _ (fun x hx => ?_) hrep
    obtain ⟨g1, g2, g3, -, -, -, -, g4⟩ := hs x (hin x hx)
    exact ⟨g1, g2, g3, g4⟩
  · have h1 := (ho x).1 h1
    exact hT.oneRoot x h1 ((hs x h1).2.2.2.1.symm.trans h2)
  · have h1 := (ho x).1 h1
    obtain ⟨-, -, -, -, g1, g2, g3, -⟩ := hs x h1
    rw [g1, g2, g3]; exact hT.plain x h1

/-- **The leader writes a door**: the port `p` of the node of the site `w` leads to a foreign node.  Its
first child becomes `o`, the one that the tree has without the pending claim. -/
theorem treeInv_door {w : Site k} {o : Option ℕ} {b u : Fin n} {p : ℕ} (hT : TreeInv S l fix False r τ)
    (hfix : fix = some (w, o) ∨ (fix = none ∧ o = (siteRec S w).kid)) (hw : OwnSite S l w)
    (hp : sitePos S w = some b) (hu : S.hop b p = some u) (hF : Foreign S l u) :
    TreeInv (put S w fun R => { R with kid := o, door := some p }) l none True r τ := by
  refine treeInv_congr (S := S) (fix := fix) (door := False) rfl (fun x => put_ownSite x) (fun x hx => ?_)
    (fun _ => ⟨w, b, p, u, (put_ownSite w).2 hw, (put_sitePos w).trans hp, ?_, hu, (put_foreign u).2 hF,
      fun y hy hy' => ?_⟩) (fun g => absurd trivial g) hT
  · refine ⟨put_sitePos x, ?_⟩
    rw [put_siteRec]
    by_cases e : x = w
    · subst e
      rw [ite_eq_left rfl]
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      unfold kidOf
      dsimp only
      rw [put_siteRec, ite_eq_left rfl]
      rcases hfix with g | ⟨g, g'⟩ <;> rw [g]
      · simp
      · exact g'
    · rw [ite_eq_right e]
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      unfold kidOf
      dsimp only
      rw [put_siteRec, ite_eq_right e]
      rcases hfix with g | ⟨g, g'⟩ <;> rw [g]
      simp [Ne.symm e]
  · rw [put_siteRec, ite_eq_left rfl]
  · by_contra e
    rw [put_siteRec, ite_eq_right e] at hy'
    exact hy' (hT.noDoors id y ((put_ownSite y).1 hy))
end

section
/-! ## The end of a slot with a command -/

variable {sn : ℕ → Snap n D k} {N T₀ l r : ℕ} {ld : Fin k}
  {b : Fin n} {Y Z L : Reg} {w : Site k} {f : NodeRec → NodeRec} {S : Snap n D k} {T : ℕ}

theorem treeOk_put (h : TreeOk S N T l ld b) : TreeOk (put S w f) N T l ld b := by
  refine (treeAt_put (treeAt_of_ok h)).ok h.pos fun i hi => ?_
  have hi := (put_mate i).1 hi
  obtain ⟨g1, g2, g3⟩ := h.resting i hi
  obtain ⟨d, g, e⟩ := put_wr (S := S) (w := w) (f := f) i
  rw [e]; cases d <;> exact ⟨g1, g2, g3⟩

/-- The leader waits with its command; the settled robot of `w` writes when it is there. -/
theorem trace_run (hsn : SlotRun sn N T₀) (h0 : TreeOk (sn 0) N T₀ l ld b) (hw : OwnSite (sn 0) l w)
    (hp : sitePos (sn 0) w = some b) (hrole : Y.role = .lead) (hcmd : Says Y) (hnt : Y.cmd ≠ .take)
    (hf : recOf Y = f)
    (hY : ∀ r co, 0 < r → r < 7 → leader ((sn 0).G.degree b) (revN ((sn 0).G.rev b)) { Y with T := T₀ + r } co r =
      ({ Y with T := T₀ + r }, none)) :
    ∀ m r q, 0 < r → r + m ≤ 7 → St (sn 0) (sn r) l ld (regs (sn 0) w f q) (sn 0).pos b (T₀ + r) r Y →
      ∃ q', St (sn 0) (sn (r + m)) l ld (regs (sn 0) w f q') (sn 0).pos b (T₀ + (r + m)) (r + m) Y ∧
        (q = true → q' = true) ∧ ∀ s, r ≤ s → s < r + m → Hit (sn 0) w s → q' = true := by
  classical
  intro m
  induction m with
  | zero => intro r q _ _ h; exact ⟨q, h, id, fun s h1 h2 => by omega⟩
  | succ m ih =>
    intro r q h1 h2 h
    obtain ⟨q1, g1, g2, g3⟩ := ih r q h1 (by omega) h
    have st := trace_round (r := r + m) (q := q1) (q' := q1 || decide (Hit (sn 0) w (r + m))) hsn h0 hw hp
      (by omega) g1 hrole hcmd hnt hf g1.lab rfl
      (fun co _ => hY (r + m) co (by omega) (by omega)) (fun g => by simp [g]) (fun g => by simp [g])
      (fun g => by simpa using g)
    refine ⟨_, st, fun g => by simp [g2 g], fun s h3 h4 h5 => ?_⟩
    by_cases e : s = r + m
    · rw [e] at h5; simp [h5]
    · simp [g3 s h3 (by omega) h5]

/-- The settled robot of `w` was at its node once in the rounds 1 to 4. -/
theorem hit_some (S : Snap n D k) (w : Site k) : (w.2 = false → Hit S w 1) ∧ (w.2 = true → Hit S w 4 ∧ Hit S w 5 ∧ ∀ r < 4, ¬ Hit S w r) := by
  unfold Hit
  refine ⟨fun g => by simp [g], fun g => ?_⟩
  simp only [g, ite_true]
  exact ⟨by simp, by simp, fun r hr => by omega⟩

/-- **Round 7 for the settled robots.** -/
theorem trace_stl (hsn : SlotRun sn N T₀) (h0 : TreeOk (sn 0) N T₀ l ld b) (hw : OwnSite (sn 0) l w)
    (hp : sitePos (sn 0) w = some b)
    (h7 : St (sn 0) (sn 7) l ld (put (sn 0) w f).reg (sn 0).pos b (T₀ + 7) 7 Y)
    (hrole : Y.role = .lead) (hcmd : Says Y) (hnt : Y.cmd ≠ .take) (hf : recOf Y = f) :
    (∀ i, ((sn 0).reg i).role = .stl → ((sn 0).reg i).lab = l →
      (sn 8).reg i = { (put (sn 0) w f).reg i with T := T₀ + 8 } ∧ (sn 8).pos i = (sn 0).pos i) ∧
    (∀ i, i ≠ ld → (sn 8).role i ≠ .neu → ((sn 8).reg i).lab = l →
      ((put (sn 0) w f).reg i).lab = l ∧
        (((put (sn 0) w f).reg i).role = .stl ∨ ((put (sn 0) w f).reg i).role = .free)) := by
  classical
  have h1 := hsn.lo
  have h2 := hsn.hi
  have h3 := hsn.div
  have hg := hsn.goods 7 (by omega)
  have hR := hsn.round 7 (by omega)
  have hO : Only (sn 7) l (· = ld) ld b { Y with T := T₀ + 7 } :=
    ⟨rfl, h7.reg, h7.pos, hrole, h7.lab, hcmd, fun i hi hne => absurd hi hne, fun g => absurd g hnt⟩
  have h0' : TreeOk (put (sn 0) w f) N T₀ l ld b := treeOk_put h0
  refine ⟨fun i g1 g2 => ?_, fun i hi g1 g2 => obey_back hR hg (by omega) (by omega) h7.mid hO i hi g1 g2⟩
  have hne : i ≠ ld := by
    intro e; rw [e] at g1; exact absurd (h0.lead.symm.trans g1) (by decide)
  obtain ⟨d, g, e⟩ := put_wr (S := sn 0) (w := w) (f := f) i
  have c1 : ((put (sn 0) w f).reg i).role = .stl := (put_role (S := sn 0) i).trans g1
  have c2 : ((put (sn 0) w f).reg i).lab = l := (put_lab (S := sn 0) i).trans g2
  obtain ⟨g3, g4⟩ := obey_stl (B' := (put (sn 0) w f).reg) hR (hsn.graph 7 (by omega)) hg (by omega) (by omega)
    (by omega) h7.mid (regs_cast (f := f) (w := w) h0.cast true) hO i hne c1 c2
    (regs_obey (q := true) (q' := true) h0 hw hp (by omega) hf id (fun _ => rfl) (fun _ => Or.inl rfl) i g1)
  rw [ite_eq_left rfl, endReg_plain (h0'.home i c1).2.2] at g3
  refine ⟨g3, g4.trans ?_⟩
  rw [e, midPos_wr]
  exact h0.ways.home i hne g1 g2

/-- **The end of a slot with a command, when the leader neither moves nor claims.** -/
theorem trace_res (hsn : SlotRun sn N T₀) (h0 : TreeOk (sn 0) N T₀ l ld b) (hw : OwnSite (sn 0) l w)
    (hp : sitePos (sn 0) w = some b)
    (h7 : St (sn 0) (sn 7) l ld (put (sn 0) w f).reg (sn 0).pos b (T₀ + 7) 7 Y)
    (hrole : Y.role = .lead) (hcmd : Says Y) (hnt : Y.cmd ≠ .take) (hf : recOf Y = f)
    (hcar : Y.carry = true) (hpr : Y.probe = 0) (hc : Y.claim = 0) (hm : Y.mode ≠ .cover) :
    Res (put (sn 0) w f) (sn 8) l ld b (T₀ + 8) id Y := by
  have h1 := hsn.lo
  have h2 := hsn.hi
  have h3 := hsn.div
  have hg := hsn.goods 7 (by omega)
  have hr' : (T₀ + 7) % 8 = 7 := by omega
  have hR := hsn.round 7 (by omega)
  have hG := hsn.graph 7 (by omega)
  have h0' : TreeOk (put (sn 0) w f) N T₀ l ld b := treeOk_put h0
  have hC := regs_cast (f := f) (w := w) h0.cast true
  have hrole7 : (sn 7).role ld = .lead := by unfold Snap.role; rw [h7.reg]; exact hrole
  have hlab : ((sn 7).reg ld).lab = l := by rw [h7.reg]; exact h7.lab
  obtain ⟨hstl, hback⟩ := trace_stl hsn h0 hw hp h7 hrole hcmd hnt hf
  refine res_id (S := put (sn 0) w f) (hsn.graph 8 le_rfl) h0' hrole h7.lab
    ⟨fun i hi h4 h5 => ?_, fun i hi h4 h5 => ?_, fun i hi h4 h5 => ?_, ?_⟩
  · rw [(endReg_role _).1] at h4
    rw [(endReg_role _).2] at h5
    rw [endReg_plain (h0'.home i h4).2.2]
    exact hstl i ((put_role (S := sn 0) i).symm.trans h4) ((put_lab (S := sn 0) i).symm.trans h5)
  · rw [(endReg_role _).1] at h4
    rw [(endReg_role _).2] at h5
    have h8 := endReg_free h4
    have h9 := h0'.free_pos i h4 h5
    obtain ⟨co, hco, hreg, hpos⟩ := hR.step i
    have hco' := hco.good hg
    obtain ⟨g5, g6⟩ := h7.mid.free i hi h4 h5
    obtain ⟨hb1, hb2, hb3⟩ := hC.free i hi h4 h5
    have hfr : ((sn 7).reg i).role = .free := by rw [g5]; exact h4
    have hlead : ∀ c ∈ co, c.role = .lead → c.lab = ((put (sn 0) w f).reg i).lab → c = { Y with T := T₀ + 7 } := by
      intro c hc' q1 q2
      obtain ⟨j, -, -, rfl⟩ := hco.mem.1 hc'
      have : j = ld := by by_contra g; exact h7.mid.not_lead j g q1 (q2.trans h5)
      rw [this]; exact h7.reg
    unfold outOf at hreg hpos
    rw [core_free ((hg i).free hfr) hco' (by omega) (by omega), hr', g5] at hreg hpos
    rw [free_follow (o := { (put (sn 0) w f).reg i with T := T₀ + 7 }) (q := Y.mv) hb1 hb2 hb3
      (fun b hb => (good_cmd (hco' b hb)).2) (fun c hc' q1 q2 q3 => by
        rw [hlead c hc' q1 q2] at q3
        rcases hcmd with g | g | g | g <;> rw [show ({ Y with T := T₀ + 7 } : Reg).cmd = Y.cmd from rfl, g] at q3 <;> cases q3)
      (fun c hc' q1 q2 => by rw [hlead c hc' q1 q2]; exact ⟨hpr, hc, hcar, rfl⟩)
      ⟨_, hco.mem.2 ⟨ld, Ne.symm hi, by rw [h7.pos, g6]; exact h9.symm, rfl⟩, hrole7, hlab.trans h5.symm⟩] at hreg hpos
    dsimp only
    rw [h8]
    refine ⟨hreg, ?_⟩
    rw [hpos, g6, goTo_congr hG]
    exact congrArg (fun v => goTo (sn 0) v Y.mv) h9
  · rw [(endReg_role _).1, (endReg_role _).2]
    exact hback i hi h4 h5
  · obtain ⟨co, hco, hreg, hpos⟩ := hR.step ld
    unfold outOf at hreg hpos
    rw [core_lead ((hg ld).lead hrole7) (by omega) (by omega), hr', h7.reg,
      leader_move (Y := { Y with T := T₀ + 7 }) hpr hc hm] at hreg hpos
    refine ⟨hreg, ?_⟩
    rw [hpos, h7.pos, goTo_congr hG]
    rfl
end

section
/-! ## The leader meets a foreign node -/

variable {sn : ℕ → Snap n D k} {N T₀ l j : ℕ} {ld : Fin k}
  {b u : Fin n} {Y Z L A : Reg} {w r : Site k} {f : NodeRec → NodeRec} {S : Snap n D k} {T p : ℕ}
  {τ : Kids (Site k)}

/-- The leader has given the command that writes `f`. -/
def Gives (f : NodeRec → NodeRec) (Y : Reg) : Prop := (Y.cmd = .setf ∨ Y.cmd = .door) ∧ recOf Y = f

theorem Gives.cmds (h : Gives f Y) : Says Y ∧ Y.cmd ≠ .take := by
  rcases h.1 with g | g
  · exact ⟨Or.inr (Or.inr (Or.inl g)), by rw [g]; decide⟩
  · exact ⟨Or.inr (Or.inr (Or.inr g)), by rw [g]; decide⟩

/-- **The rounds 0 to 6 of a slot with a command.**  The register is `Z` until the leader has read the
record of its node, and `Y` from then on; in round 7 the record is written. -/
theorem reach_put (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ l ld b)
    (hw : OwnSite (sn 0) l w) (hp : sitePos (sn 0) w = some b)
    (hZi : Z.id = ((sn 0).reg ld).id) (hZl : Z.lab = l) (hZr : Z.role = .lead) (hZg : Z.got = false)
    (hZc : Z.cmd = .no ∨ Gives f Z)
    (hYi : Y.id = ((sn 0).reg ld).id) (hYl : Y.lab = l) (hYr : Y.role = .lead) (hYc : Gives f Y)
    (hZ : ∀ r co, 0 < r → r < 4 → leader ((sn 0).G.degree b) (revN ((sn 0).G.rev b)) { Z with T := T₀ + r } co r =
      ({ Z with T := T₀ + r }, none))
    (hY : ∀ r co, 0 < r → r < 7 → leader ((sn 0).G.degree b) (revN ((sn 0).G.rev b)) { Y with T := T₀ + r } co r =
      ({ Y with T := T₀ + r }, none))
    (h1 : ∀ co c, CoOf (sn 0) ld co → rd { (sn 0).reg ld with T := T₀ } co 0 = some c →
      recHere c = siteRec (sn 0) w →
      leader ((sn 0).G.degree b) (revN ((sn 0).G.rev b)) { (sn 0).reg ld with T := T₀ } co 0 =
        ({ Y with T := T₀ }, none))
    (h2 : ∀ co, CoOf (sn 0) ld co → rd { (sn 0).reg ld with T := T₀ } co 0 = none →
      leader ((sn 0).G.degree b) (revN ((sn 0).G.rev b)) { (sn 0).reg ld with T := T₀ } co 0 =
        ({ Z with T := T₀ }, none))
    (h3 : ∀ co c, rd { Z with T := T₀ + 4 } co 4 = some c → recHere c = siteRec (sn 0) w →
      leader ((sn 0).G.degree b) (revN ((sn 0).G.rev b)) { Z with T := T₀ + 4 } co 4 =
        ({ Y with T := T₀ + 4 }, none)) :
    St (sn 0) (sn 7) l ld (put (sn 0) w f).reg (sn 0).pos b (T₀ + 7) 7 Y := by
  have hc := (h.rest ld (by rw [h.lead]; decide)).2.2.2.2
  have hgot := (h.rest2 ld (by rw [h.lead]; decide)).2
  obtain ⟨u1, u2⟩ := hYc.cmds
  obtain ⟨t1, t2⟩ := hit_some (sn 0) w
  obtain ⟨i, c⟩ := w
  cases c with
  | false =>
    have s1 := lead_round (Y' := Y) (r := 0) hsn (by omega) h.st h.cast h.lead hc hYl hYi fun co hco => by
      obtain ⟨c, g1, -, g3⟩ := read0 h hw hp h.lab hgot hgot hco T₀
      exact h1 co c hco g1 g3
    obtain ⟨q, g1, -, g3⟩ := trace_run (f := f) hsn h hw hp hYr u1 u2 hYc.2 hY 6 1 false (by omega) le_rfl s1
    obtain rfl := g3 1 le_rfl (by omega) (t1 rfl)
    exact g1
  | true =>
    obtain ⟨t4, t5, t0⟩ := t2 rfl
    have s1 := lead_round (Y' := Z) (r := 0) hsn (by omega) h.st h.cast h.lead hc hZl hZi
      fun co hco => h2 co hco (read0_none h hw hp h.lab hgot hgot hco T₀)
    have st : ∀ r, 0 < r → r < 4 → St (sn 0) (sn r) l ld (sn 0).reg (sn 0).pos b (T₀ + r) r Z →
        St (sn 0) (sn (r + 1)) l ld (sn 0).reg (sn 0).pos b (T₀ + (r + 1)) (r + 1) Z := by
      intro r q1 q2 q3
      rcases hZc with g | g
      · exact lead_round hsn (by omega) q3 h.cast hZr g hZl rfl fun co _ => hZ r co q1 q2
      · exact trace_round (f := f) (w := (i, true)) (q := false) (q' := false) hsn h hw hp (by omega) q3 hZr
          g.cmds.1 g.cmds.2 g.2 hZl rfl (fun co _ => hZ r co q1 q2) id (fun g => absurd g (t0 r q2))
          fun g => by cases g
    have s4 := st 3 (by omega) (by omega) (st 2 (by omega) (by omega) (st 1 (by omega) (by omega) s1))
    have l4 : ∀ co, CoOf (sn 4) ld co → leader ((sn 0).G.degree b) (revN ((sn 0).G.rev b))
        { Z with T := T₀ + 4 } co 4 = ({ Y with T := T₀ + 4 }, none) := by
      intro co hco
      obtain ⟨g1, -, g3⟩ := read4 h hw hp hZg hZr s4 hco (T₀ + 4)
      exact h3 co _ g1 g3
    have s5 : ∃ q, St (sn 0) (sn 5) l ld (regs (sn 0) (i, true) f q) (sn 0).pos b (T₀ + 5) 5 Y := by
      rcases hZc with g | g
      · exact ⟨false, lead_round (r := 4) hsn (by omega) s4 h.cast hZr g hYl (hYi.trans hZi.symm) l4⟩
      · exact ⟨true, trace_round (f := f) (w := (i, true)) (q := false) (q' := true) (r := 4) hsn h hw hp
          (by omega) s4 hZr g.cmds.1 g.cmds.2 g.2 hYl (hYi.trans hZi.symm) l4 (fun _ => rfl) (fun _ => rfl)
          fun _ => Or.inr t4⟩
    obtain ⟨q, s5⟩ := s5
    obtain ⟨q', g1, -, g3⟩ := trace_run (f := f) hsn h hw hp hYr u1 u2 hYc.2 hY 2 5 q (by omega) le_rfl s5
    obtain rfl := g3 5 le_rfl (by omega) t5
    exact g1

theorem event_gives (h : Gives f A) (e : Ev) : Gives f (event A e) := by
  have h1 : (event A e).cmd = A.cmd ∧ (event A e).a1 = A.a1 ∧ (event A e).a2 = A.a2 := by
    unfold event; split <;> exact ⟨rfl, rfl, rfl⟩
  refine ⟨by rw [h1.1]; exact h.1, ?_⟩
  rw [← h.2]; funext R; unfold recOf; rw [h1.1, h1.2.1, h1.2.2]

theorem newDep_none {Y : Reg} (h : Y.mv = none) : newDep Y = Y.dep := by unfold newDep; rw [h]; rfl

/-- **The slot in which the leader gets the event `meet`**: the door is written, and the tree is whole
again. -/
theorem meet_next (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ ((sn 0).reg ld).lab ld b)
    (hw : OwnSite (sn 0) ((sn 0).reg ld).lab w) (hp : sitePos (sn 0) w = some b)
    (hT : TreeInv (put (sn 0) w f) ((sn 0).reg ld).lab none True r τ)
    (hl : A.lab = ((sn 0).reg ld).lab) (hr : A.role = .lead) (hcar : A.carry = true) (htr : A.transit = false)
    (hok : A.ok = 0) (hmv : A.mv = none) (hcl : A.claim = 0) (hpr : A.probe = 0) (hg : Gives f A)
    (hlen : τ.sites.length = A.t) (hcr : crew (sn 0) ((sn 0).reg ld).lab = A.s) (hlt : A.t < A.s)
    (hsm : A.s < 2 * N) (hcov : 2 * covered τ ≤ A.t) {v : Visit (Site k)} (hv : v ∈ τ.tour) (hvs : v.site = w)
    (hd : A.dep = v.dep)
    (h7 : St (sn 0) (sn 7) ((sn 0).reg ld).lab ld (put (sn 0) w f).reg (sn 0).pos b (T₀ + 7) 7 (event A .meet)) :
    SyncLinearCover.TreeStep (sn 0) (sn 8) N (j + 1) ld := by
  have hG := hsn.graph 8 le_rfl
  have h0' : TreeOk (put (sn 0) w f) N T₀ ((sn 0).reg ld).lab ld b := treeOk_put h
  have hll : ((put (sn 0) w f).reg ld).lab = ((sn 0).reg ld).lab := put_lab ld
  refine treeStep_put (w := w) (f := f) (treeAt_of_ok h) rfl hG ?_
  obtain ⟨g1, g2⟩ := (event_gives hg .meet).cmds
  obtain ⟨⟨k1, k2, k3, -, k5⟩, k6, k7, k8, k9⟩ := event_kept A .meet
  have hnc : (event A .meet).mode ≠ .cover := by rcases k8 with g | g <;> rw [g] <;> decide
  have e1 : (event A .meet).carry = A.carry ∧ (event A .meet).transit = A.transit ∧ (event A .meet).ok = A.ok ∧
      (event A .meet).mv = A.mv ∧ (event A .meet).ev = .meet ∧ (event A .meet).t = A.t ∧ (event A .meet).s = A.s ∧
      (event A .meet).dep = A.dep := by
    unfold event; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := e1
  have hR := trace_res hsn h hw hp h7 (k3.trans hr) g1 g2 (event_gives hg .meet).2 (e1.trans hcar) (k6.trans hpr)
    (k7.trans hcl) hnc
  have hgo : goTo (put (sn 0) w f) b (event A .meet).mv = b := by rw [e4, hmv]; rfl
  refine next_of_res (T := T₀) (b := b) (by rw [hll]; exact h0') (by rw [hll]; exact hR) (k3.trans hr) (e2.trans htr)
    (e3.trans hok) (fun i hi => (put_role i).trans ((slot_hist hsn 8 le_rfl i).2.1 hi)) fun hF => ?_
  rw [hll] at hF
  have hrs := res_resting (b' := b) h0' (k3.trans hr) (k2.trans hl) hR hgo
  have hEv : EventOk N (event A .meet) := by unfold EventOk; rw [e5, e6, e7]; exact ⟨hlt, hsm⟩
  refine leadInv_new (S := put (sn 0) w f) (w₁ := w) (r := r) (τ := τ) hG hR (by rw [e5]; simpa using hT) (hlen.trans e6.symm)
    (put_crew.trans (hcr.trans e7.symm)) hF (k2.trans hl) (k6.trans hpr) (k7.trans hcl) hEv
    ((put_ownSite w).2 hw) ((put_sitePos w).trans hp) hgo ?_
  have hdep : ((sn 8).reg ld).dep = v.dep := by
    rw [hR.lead.1]; change newDep (event A .meet) = _
    rw [newDep_none (e4.trans hmv), e8]; exact hd
  have hm8 : ((sn 8).reg ld).mode = (event A .meet).mode := by rw [hR.lead.1]; rfl
  have hp8 : ((sn 8).reg ld).probe = 0 := by rw [hR.lead.1]; exact k6.trans hpr
  have hc8 : ((sn 8).reg ld).claim = 0 := by rw [hR.lead.1]; exact k7.trans hcl
  have he8 : ((sn 8).reg ld).ev ≠ .no := by
    rw [hR.lead.1]; change (event A .meet).ev ≠ _; rw [e5]; decide
  unfold ModeInv
  rw [hm8]
  by_cases hd0 : A.dep = 0
  · have hm : event A .meet = startTour { A with ev := .meet, scan := 0 } .uncover := by
      unfold event; rw [ite_eq_left (by simp [hd0])]
    have hm' : (event A .meet).mode = .uncover := by rw [hm]; rfl
    rw [hm']
    obtain ⟨a, ha, -⟩ := hT.shape
    refine ⟨hrs, hp8, hc8, he8, [], ⟨r, 0, none⟩, Kids.walk r 0 a, by rw [ha]; rfl, ?_, ⟨?_, ?_, fun g => absurd rfl g⟩,
      fun z hz => (List.not_mem_nil hz).elim⟩
    · have hdoor := hT
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hT
      have : v.dep = 0 := hd.symm.trans hd0
      rw [ha] at hv
      simp only [Kids.tour, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact hvs
      · exact ((walk_dep a r 0 v hv).2 this).symm.trans hvs
    · rw [hdep]; exact hd.symm.trans hd0
    · rw [hR.lead.1, hm]; rfl
  · have hm : (event A .meet).mode = .ret := by
      unfold event; rw [ite_eq_right (by simp [hd0])]
    rw [hm]
    refine ⟨hrs, hp8, hc8, he8, ?_, v, hv, hvs, hdep⟩
    rw [hR.lead.1]; exact hcov.trans e6.symm.le
end

section
/-! ## The decision of the leader when the probers are back -/

theorem minO_eq {l : List ℕ} {p : ℕ} (h1 : p ∈ l) (h2 : ∀ x ∈ l, p ≤ x) : minO l = some p := by
  induction l with
  | nil => exact absurd h1 List.not_mem_nil
  | cons a l ih =>
    have e : minO (a :: l) = omin (some a) (minO l) := rfl
    rw [e]
    by_cases h3 : p ∈ l
    · rw [ih h3 fun x hx => h2 x (List.mem_cons_of_mem _ hx)]
      have := h2 a List.mem_cons_self
      change some (min a p) = _; rw [Nat.min_eq_right this]
    · obtain rfl : p = a := (List.mem_cons.1 h1).resolve_right h3
      cases h4 : minO l with
      | none => rfl
      | some m =>
        have hm : m ∈ l := by
          clear ih h1 h2 h3 e
          induction l generalizing m with
          | nil => cases h4
          | cons b l ih =>
            have e : minO (b :: l) = omin (some b) (minO l) := rfl
            rw [e] at h4
            cases h5 : minO l with
            | none => rw [h5] at h4; cases h4; exact List.mem_cons_self
            | some m' =>
              rw [h5] at h4
              have h4 : min b m' = m := Option.some.inj h4
              rcases Nat.le_total b m' with g | g
              · rw [Nat.min_eq_left g] at h4; rw [← h4]; exact List.mem_cons_self
              · rw [Nat.min_eq_right g] at h4; rw [← h4]; exact List.mem_cons_of_mem _ (ih _ h5)
        have := h2 m (List.mem_cons_of_mem _ hm)
        change some (min p m) = _; rw [Nat.min_eq_left this]

theorem minO_nil {l : List ℕ} (h : ∀ x, x ∉ l) : minO l = none := by
  rw [List.eq_nil_iff_forall_not_mem.2 h]; rfl

/-- The robots that the leader asks. -/
def Asked (Y : Reg) (co : List Reg) (c : Reg) : Prop := c = Y ∨ (c ∈ co ∧ c.role = .free ∧ c.lab = Y.lab)

variable {deg : ℕ} {rv : ℕ → ℕ} {Y : Reg} {co : List Reg} {p : ℕ}

theorem seen_mem {q : Reg → Bool} {x : ℕ} :
    x ∈ ((Y :: co.filter fun b => b.role == .free && b.lab == Y.lab).filter q).filterMap (·.resp) ↔
      ∃ c, Asked Y co c ∧ q c = true ∧ c.resp = some x := by
  simp only [List.mem_filterMap, List.mem_filter, List.mem_cons, Bool.and_eq_true, beq_iff_eq, Asked]
  constructor
  · rintro ⟨c, ⟨h1, h2⟩, h3⟩; exact ⟨c, h1, h2, h3⟩
  · rintro ⟨c, h1, h2, h3⟩; exact ⟨c, ⟨h1, h2⟩, h3⟩

/-- The leader's register after it has decided on the door `p`. -/
def doorReg (Y : Reg) (p : ℕ) : Reg :=
  { issue Y .door Y.vf (some p) none with probe := 0, got := false, ev := .meet, scan := 2 }

/-- The leader's register after it has decided to take the node behind the port `p`; `q` leads back. -/
def goReg (Y : Reg) (p q : ℕ) : Reg :=
  { issue Y .setf (some p) none none with
    probe := 0, claim := 1, clp := some p, retp := some q, mv := some p, got := true, scan := 1 }

theorem decide_door (h1 : ∃ c, Asked Y co c ∧ c.probe = 3 ∧ c.res = 3 ∧ c.resp = some p)
    (h2 : ∀ c x, Asked Y co c → c.probe = 3 → c.res = 3 → c.resp = some x → p ≤ x) :
    expandDecide deg rv Y co = doorReg Y p := by
  unfold expandDecide
  dsimp only
  rw [minO_eq (p := p)]
  · rfl
  · obtain ⟨c, g1, g2, g3, g4⟩ := h1
    exact seen_mem.2 ⟨c, g1, by simp [g2, g3], g4⟩
  · intro x hx
    obtain ⟨c, g1, g2, g3⟩ := seen_mem.1 hx
    simp only [Bool.and_eq_true, beq_iff_eq] at g2
    exact h2 c x g1 g2.1 g2.2 g3

theorem decide_go (h0 : ∀ c, Asked Y co c → c.resp ≠ none → c.res ≠ 3)
    (h1 : ∃ c, Asked Y co c ∧ c.probe = 3 ∧ c.res ≤ 1 ∧ c.resp = some p)
    (h2 : ∀ c x, Asked Y co c → c.probe = 3 → c.res ≤ 1 → c.resp = some x → p ≤ x) :
    expandDecide deg rv Y co = goReg Y p (rv p) := by
  unfold expandDecide
  dsimp only
  rw [minO_nil (l := List.filterMap _ _) (fun x hx => ?_)]
  · dsimp only
    rw [minO_eq (p := p)]
    · rfl
    · obtain ⟨c, g1, g2, g3, g4⟩ := h1
      exact seen_mem.2 ⟨c, g1, by simp [g2, g3], g4⟩
    · intro x hx
      obtain ⟨c, g1, g2, g3⟩ := seen_mem.1 hx
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at g2
      exact h2 c x g1 g2.1 g2.2 g3
  · obtain ⟨c, g1, g2, g3⟩ := seen_mem.1 hx
    simp only [Bool.and_eq_true, beq_iff_eq] at g2
    exact h0 c g1 (by rw [g3]; simp) g2.2

/-- Whom the leader asks: itself and its mates. -/
theorem asked_iff {S : Snap n D k} {N T t : ℕ} {ld : Fin k} {b : Fin n}
    (h : TreeOk S N T (S.reg ld).lab ld b) (hco : CoOf S ld co) (c : Reg) :
    Asked { S.reg ld with T := t } co c ↔ c = { S.reg ld with T := t } ∨ ∃ i, Mate S ld i ∧ c = S.reg i := by
  unfold Asked
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨g1, g2, g3⟩
    obtain ⟨i, -, -, rfl⟩ := hco.mem.1 g1
    exact ⟨i, (mate_def (treeAt_of_ok h) i).2 ⟨g2, g3⟩, rfl⟩
  · rintro ⟨i, g1, rfl⟩
    obtain ⟨g2, g3⟩ := (mate_def (treeAt_of_ok h) i).1 g1
    refine ⟨hco.mem.2 ⟨i, fun e => ?_, (h.resting i g1).1.trans h.pos.symm, rfl⟩, g2, g3⟩
    rw [e, h.lead] at g2; cases g2

/-- Some robot of the tree `ld` has answered `res` for the port `p`, where `q res`. -/
def Answer (S : Snap n D k) (ld : Fin k) (q : ℕ → Prop) (p : ℕ) : Prop :=
  ∃ i, (i = ld ∨ Mate S ld i) ∧ (S.reg i).probe = 3 ∧ q (S.reg i).res ∧ (S.reg i).resp = some p

theorem asked_answer {S : Snap n D k} {N T t : ℕ} {ld : Fin k} {b : Fin n}
    (h : TreeOk S N T (S.reg ld).lab ld b) (hco : CoOf S ld co) {q : ℕ → Prop} {p : ℕ} :
    (∃ c, Asked { S.reg ld with T := t } co c ∧ c.probe = 3 ∧ q c.res ∧ c.resp = some p) ↔
      Answer S ld q p := by
  constructor
  · rintro ⟨c, g1, g2⟩
    rcases (asked_iff h hco c).1 g1 with rfl | ⟨i, g3, rfl⟩
    · exact ⟨ld, Or.inl rfl, g2⟩
    · exact ⟨i, Or.inr g3, g2⟩
  · rintro ⟨i, rfl | g1, g2⟩
    · exact ⟨_, (asked_iff h hco _).2 (Or.inl rfl), g2⟩
    · exact ⟨_, (asked_iff h hco _).2 (Or.inr ⟨i, g1, rfl⟩), g2⟩

theorem answer_least {S : Snap n D k} {ld : Fin k} {q : ℕ → Prop} (h : ∃ p, Answer S ld q p) :
    ∃ p, Answer S ld q p ∧ ∀ x, Answer S ld q x → p ≤ x := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun x hx => Nat.find_min' h hx⟩
end

section
/-! ## The two slots in which the leader acts on a foreign node -/

variable {sn : ℕ → Snap n D k} {N T₀ j : ℕ} {ld : Fin k}
  {b u : Fin n} {w r : Site k} {τ : Kids (Site k)} {p : ℕ}
  {pre post : List (Visit (Site k))} {v : Visit (Site k)}

/-- What `door` writes. -/
def doorRec (o : Option ℕ) (p : ℕ) (R : NodeRec) : NodeRec := { R with kid := o, door := some p }

/-- **A prober has seen another tree** (`res = 3`): the leader writes the door and has the event `meet`. -/
theorem foreign_next (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ ((sn 0).reg ld).lab ld b)
    (hE : Exp (sn 0) ((sn 0).reg ld) b w r τ pre v post) (hL : Free ((sn 0).reg ld))
    (hpr : ((sn 0).reg ld).probe = 3) (hlt : ((sn 0).reg ld).t < ((sn 0).reg ld).s)
    (hsm : ((sn 0).reg ld).s < 2 * N) (hP : ProbeInv (sn 0) ld b w)
    (hf : ∃ p, Answer (sn 0) ld (· = 3) p) : SyncLinearCover.TreeStep (sn 0) (sn 8) N (j + 1) ld := by
  have a2 := hsn.hi
  have hN := (h.rest ld (by rw [h.lead]; decide)).1
  have hgot := (h.rest2 ld (by rw [h.lead]; decide)).2
  obtain ⟨p, ⟨i, hi, g1, g2, g3⟩, hmin⟩ := answer_least hf
  obtain ⟨-, hvf, -, -, hall⟩ := hP
  have hu : ∃ u, (sn 0).hop b p = some u ∧ Foreign (sn 0) ((sn 0).reg ld).lab u := by
    rcases hall i hi with ⟨q, -⟩ | ⟨p', u, q1, -, -, q2, -, -, -, q3⟩
    · rw [g3] at q; cases q
    · obtain rfl : p = p' := Option.some.inj (g3.symm.trans q1)
      rcases (q3 hpr).2 with q | q | q
      · omega
      · exact ⟨u, q2, q.2⟩
      · omega
  obtain ⟨u, hu, hF⟩ := hu
  have hdec : ∀ co, CoOf (sn 0) ld co → ∀ deg rv, leader deg rv { (sn 0).reg ld with T := T₀ } co 0 =
      (expTail { doorReg ((sn 0).reg ld) p with T := T₀ } co 0, none) := by
    intro co hco deg rv
    rw [leader_expand (T := T₀) (by exact hN) rfl (by omega) (by exact hE.mode) (by decide)
      (by change ((sn 0).reg ld).probe ≠ 2; omega) (by exact hL.claim), expandStep_eq,
      ite_eq_right (by simp), ite_eq_left (by simp [hpr]), decide_door (p := p)]
    · rfl
    · exact (asked_answer (q := (· = 3)) h hco).2 ⟨i, hi, g1, g2, g3⟩
    · intro c x q1 q2 q3 q4
      exact hmin x ((asked_answer (q := (· = 3)) h hco).1 ⟨c, q1, q2, q3, q4⟩)
  have htail : ∀ (co : List Reg) (r t : ℕ) (c : Reg), rd { doorReg ((sn 0).reg ld) p with T := t } co r = some c →
      expTail { doorReg ((sn 0).reg ld) p with T := t } co r =
        { event { doorReg ((sn 0).reg ld) p with got := true } .meet with T := t } := by
    intro co r t c q
    unfold expTail
    rw [ite_eq_right (by simp [doorReg]), ite_eq_right (by simp [doorReg]), q]
    dsimp only
    rw [ite_eq_left (by simp [doorReg]), event_T]
  have hrd : ∀ co, rd { doorReg ((sn 0).reg ld) p with T := T₀ } co 0 = rd { (sn 0).reg ld with T := T₀ } co 0 :=
    fun co => rd_congr (a := { doorReg ((sn 0).reg ld) p with T := T₀ }) (a' := { (sn 0).reg ld with T := T₀ })
      rfl hgot.symm co 0
  have hgA : Gives (doorRec ((sn 0).reg ld).vf p) { doorReg ((sn 0).reg ld) p with got := true } := ⟨Or.inr rfl, rfl⟩
  have hgZ : Gives (doorRec ((sn 0).reg ld).vf p) (doorReg ((sn 0).reg ld) p) := ⟨Or.inr rfl, rfl⟩
  obtain ⟨⟨k1, k2, k3, -, k5⟩, k6, k7, k8, k9⟩ := event_kept { doorReg ((sn 0).reg ld) p with got := true } .meet
  have hcalm : Calm (event { doorReg ((sn 0).reg ld) p with got := true } .meet) :=
    ⟨by rw [k6]; exact Nat.zero_le _, fun g => (by rw [k6] at g; cases g), Or.inl (k7.trans hL.claim), Or.inr k8⟩
  have hcalmZ : Calm (doorReg ((sn 0).reg ld) p) :=
    ⟨Nat.zero_le _, fun g => (by cases g), Or.inl hL.claim, Or.inl hE.mode⟩
  have h7 := reach_put (f := doorRec ((sn 0).reg ld).vf p) (Z := doorReg ((sn 0).reg ld) p)
    (Y := event { doorReg ((sn 0).reg ld) p with got := true } .meet) hsn h hE.site hE.node rfl rfl hL.role rfl
    (Or.inr hgZ) k1 k2 (k3.trans hL.role) (event_gives hgA .meet)
    (fun r co q1 q2 => leader_calm (Y := { doorReg ((sn 0).reg ld) p with T := T₀ + r }) (N := N) (T := T₀ + r)
      hN rfl (by omega) (by omega) q1 ⟨hcalmZ.1, hcalmZ.2, hcalmZ.3, hcalmZ.4⟩
      (Or.inr (rd_got (Or.inr ⟨by omega, by omega⟩))))
    (fun r co q1 q2 => leader_calm (N := N) (T := T₀ + r)
      (Y := { event { doorReg ((sn 0).reg ld) p with got := true } .meet with T := T₀ + r })
      (k5.trans hN) rfl (by omega) q2 q1 ⟨hcalm.1, hcalm.2, hcalm.3, hcalm.4⟩ (Or.inr (rd_got (Or.inl k9))))
    (fun co c hco q1 _ => by
      rw [hdec co hco]
      refine Prod.ext (htail co 0 T₀ c ?_) rfl
      rw [← q1]; exact hrd co)
    (fun co hco q1 => by
      rw [hdec co hco]
      refine Prod.ext ?_ rfl
      unfold expTail
      rw [ite_eq_right (by simp [doorReg]), ite_eq_right (by simp [doorReg]),
        show rd { doorReg ((sn 0).reg ld) p with T := T₀ } co 0 = none from by
          rw [← q1]; exact hrd co])
    (fun co c q1 _ => by
      rw [leader_expand (T := T₀ + 4) (by exact hN) rfl (by omega) (by exact hE.mode) (by decide)
        (by change (0 : ℕ) ≠ 2; decide) (by exact hL.claim), expandStep_eq, ite_eq_right (by simp [doorReg]),
        ite_eq_right (by simp [doorReg])]
      exact Prod.ext (htail co 4 (T₀ + 4) c q1) rfl)
  refine meet_next (A := { doorReg ((sn 0).reg ld) p with got := true }) (v := v) hsn h hE.site hE.node
    (treeInv_door hE.tree (Or.inr ⟨rfl, hvf⟩) hE.site hE.node hu hF) rfl hL.role hL.carry hL.transit hL.ok hL.mv
    hL.claim rfl hgA hE.len hE.crew hlt hsm ?_ (by rw [hE.tour]; simp) hE.vsite hE.dep h7
  rw [hE.cov]; change _ ≤ ((sn 0).reg ld).t; omega

/-- **The leader is back from a claim that it has lost**: the node is a node of another tree. -/
theorem lost_next (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ ((sn 0).reg ld).lab ld b)
    (hw : OwnSite (sn 0) ((sn 0).reg ld).lab w) (hp : sitePos (sn 0) w = some b)
    (hT : TreeInv (sn 0) ((sn 0).reg ld).lab (some (w, ((sn 0).reg ld).vf)) False r τ)
    (hm : ((sn 0).reg ld).mode = .expand) (hcar : ((sn 0).reg ld).carry = true)
    (hpr : ((sn 0).reg ld).probe = 0) (hcl : ((sn 0).reg ld).claim = 4) (hok : ((sn 0).reg ld).ok = 0)
    (hclp : ((sn 0).reg ld).clp = some p) (hu : (sn 0).hop b p = some u)
    (hF : Foreign (sn 0) ((sn 0).reg ld).lab u)
    (hlen : τ.sites.length = ((sn 0).reg ld).t) (hcr : crew (sn 0) ((sn 0).reg ld).lab = ((sn 0).reg ld).s)
    (hlt : ((sn 0).reg ld).t < ((sn 0).reg ld).s) (hsm : ((sn 0).reg ld).s < 2 * N)
    (hcov : 2 * covered τ ≤ ((sn 0).reg ld).t) (hv : v ∈ τ.tour) (hvs : v.site = w)
    (hd : ((sn 0).reg ld).dep = v.dep) : SyncLinearCover.TreeStep (sn 0) (sn 8) N (j + 1) ld := by
  have a2 := hsn.hi
  obtain ⟨hN, -, htr, -, hcmd⟩ := h.rest ld (by rw [h.lead]; decide)
  obtain ⟨hmv, hgot⟩ := h.rest2 ld (by rw [h.lead]; decide)
  obtain ⟨A, hA⟩ : ∃ A : Reg, A = issue { (sn 0).reg ld with got := true, claim := 0 } .door
    ((sn 0).reg ld).vf (some p) none := ⟨_, rfl⟩
  have hg : Gives (doorRec ((sn 0).reg ld).vf p) A := by rw [hA]; exact ⟨Or.inr rfl, rfl⟩
  have hback : ∀ t, claimBack { (sn 0).reg ld with T := t, got := true } = { event A .meet with T := t } := by
    intro t
    unfold claimBack
    rw [ite_eq_left (by simp [hok]), hA, event_T, ← hclp]; rfl
  have hA2 : A.probe = 0 ∧ A.claim = 0 ∧ A.N = N ∧ A.got = true ∧ A.role = .lead ∧ A.id = ((sn 0).reg ld).id ∧
      A.lab = ((sn 0).reg ld).lab ∧ A.carry = true ∧ A.transit = false ∧ A.ok = 0 ∧ A.mv = none ∧
      A.t = ((sn 0).reg ld).t ∧ A.s = ((sn 0).reg ld).s ∧ A.dep = ((sn 0).reg ld).dep := by
    rw [hA]; exact ⟨hpr, rfl, hN, rfl, h.lead, rfl, rfl, hcar, htr, hok, hmv, rfl, rfl, rfl⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ := hA2
  obtain ⟨⟨k1, k2, k3, -, k5⟩, k6, k7, k8, k9⟩ := event_kept A .meet
  have hcalm : Calm (event A .meet) :=
    ⟨by rw [k6, b1]; exact Nat.zero_le _, fun g => (by rw [k6, b1] at g; cases g), Or.inl (k7.trans b2), Or.inr k8⟩
  have h7 := reach_put (f := doorRec ((sn 0).reg ld).vf p) (Z := (sn 0).reg ld)
    (Y := event A .meet) hsn h hw hp rfl rfl h.lead hgot
    (Or.inl hcmd) (k1.trans b6) (k2.trans b7) (k3.trans b5) (event_gives hg .meet)
    (fun r co q1 q2 => leader_calm (Y := { (sn 0).reg ld with T := T₀ + r }) (N := N) (T := T₀ + r)
      hN rfl (by omega) (by omega) q1 ⟨by change ((sn 0).reg ld).probe ≤ 1; omega,
        fun g => (by have : ((sn 0).reg ld).probe = 1 := g; omega), Or.inr hcl, Or.inl hm⟩
      (Or.inr (rd_got (Or.inr ⟨by omega, by omega⟩))))
    (fun r co q1 q2 => leader_calm (N := N) (T := T₀ + r) (Y := { event A .meet with T := T₀ + r })
      (k5.trans b3) rfl (by omega) q2 q1 ⟨hcalm.1, hcalm.2, hcalm.3, hcalm.4⟩ (Or.inr (rd_got (Or.inl (k9.trans b4)))))
    (fun co c hco q1 _ => by
      rw [leader_claim4 (T := T₀) (by exact hN) rfl (by omega) (by exact hm) (by decide) (by exact hpr)
        (by exact hcl), q1]
      exact Prod.ext (hback T₀) rfl)
    (fun co hco q1 => by
      rw [leader_claim4 (T := T₀) (by exact hN) rfl (by omega) (by exact hm) (by decide) (by exact hpr)
        (by exact hcl), q1])
    (fun co c q1 _ => by
      rw [leader_claim4 (T := T₀ + 4) (by exact hN) rfl (by omega) (by exact hm) (by decide) (by exact hpr)
        (by exact hcl), q1]
      exact Prod.ext (hback (T₀ + 4)) rfl)
  exact meet_next (A := A) (v := v) hsn h hw hp (treeInv_door hT (Or.inl rfl) hw hp hu hF) b7 b5 b8 b9 b10 b11 b2 b1
    hg (hlen.trans b12.symm) (hcr.trans b13.symm) (by omega) (by omega) (by omega) hv hvs (b14.trans hd) h7
end

section
/-! ## The slot in which the leader decides to take a node -/

variable {sn : ℕ → Snap n D k} {N T₀ j : ℕ} {ld : Fin k}
  {b u : Fin n} {w r : Site k} {τ : Kids (Site k)} {p : ℕ}
  {pre post : List (Visit (Site k))} {v : Visit (Site k)}

theorem leader_go {deg : ℕ} {rv : ℕ → ℕ} {Y : Reg} {co : List Reg} {r N T : ℕ} (hN : Y.N = N) (hT : Y.T = T)
    (h1 : T < L0 N) (hm : Y.mode = .expand) (hr : r < 7) (hp : Y.probe = 0) (hc : Y.claim = 1) (hs : Y.scan = 1) :
    leader deg rv Y co r = (Y, none) := by
  unfold leader
  rw [ite_eq_right (by simp [hp]), ite_eq_right (by simp; omega)]
  dsimp only
  rw [leader_start hN hT h1 (by rw [hm]; decide), ite_eq_right (by simp [hc]), ite_eq_right (by simp [hc]), hm]
  dsimp only
  rw [expandStep_eq, ite_eq_right (by simp [hp]), ite_eq_right (by simp [hp])]
  unfold expTail
  rw [ite_eq_left (by simp [hs])]

/-- Round 7 for an unsettled robot whose leader leaves for a new node: the least one goes with it. -/
theorem free_go {deg : ℕ} {rv : ℕ → ℕ} {o : Reg} {co : List Reg} {q : Option ℕ}
    (h1 : o.transit = false) (h2 : o.probe ≠ 2) (hw : ∀ b ∈ co, b.walk = false)
    (hl : ∀ b ∈ co, b.role = .lead → b.lab = o.lab →
      b.cmd = .setf ∧ b.probe = 0 ∧ b.claim = 1 ∧ b.mv = q)
    (he : ∃ b ∈ co, b.role = .lead ∧ b.lab = o.lab) :
    freeStep deg rv o co 7 = if minFree o co then ({ o with claim := 1 }, q) else (o, none) := by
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
    obtain ⟨h6, h7, h8, h9⟩ := hl b h5 h4.1 h4.2
    dsimp only
    rw [ite_eq_right (by simp [hw b h5])]
    unfold follow
    simp [h6, h7, h8, h9]

/-- The unsettled robot with the least identifier. -/
def Least (S : Snap n D k) (ld i : Fin k) : Prop := Mate S ld i ∧ ∀ m, Mate S ld m → (S.reg i).id ≤ (S.reg m).id

theorem least_exists {S : Snap n D k} (h : ∃ i, Mate S ld i) : ∃ i, Least S ld i := by
  classical
  obtain ⟨i, h1, h2⟩ := Finset.exists_min_image (Finset.univ.filter fun i => Mate S ld i) (fun i => (S.reg i).id)
    (by obtain ⟨i, hi⟩ := h; exact ⟨i, by simp [hi]⟩)
  exact ⟨i, (Finset.mem_filter.1 h1).2, fun m hm => h2 m (by simp [hm])⟩

/-- What `setf` writes. -/
def kidRec (o : Option ℕ) (R : NodeRec) : NodeRec := { R with kid := o }

/-- **A prober has seen no labelled tree** (`res ≤ 1`), and none a foreign one: the leader takes the port
as the first child of its node and goes there, with the least unsettled robot. -/
theorem claim_next (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ ((sn 0).reg ld).lab ld b)
    (hE : Exp (sn 0) ((sn 0).reg ld) b w r τ pre v post) (hL : Free ((sn 0).reg ld))
    (hpr : ((sn 0).reg ld).probe = 3) (hdmv : ((sn 0).reg ld).dmv = 0)
    (hadd : ((sn 0).reg ld).added < ((sn 0).reg ld).quota)
    (hlt : ((sn 0).reg ld).t < ((sn 0).reg ld).s) (hsm : ((sn 0).reg ld).s < 2 * N) (hv : v.came = none)
    (hoff : ((sn 0).reg ld).off < (sn 0).G.degree b)
    (hcl : ClosedTo (sn 0) ((sn 0).reg ld).lab b ((sn 0).reg ld).off) (hP : ProbeInv (sn 0) ld b w)
    (hf : ¬ ∃ p, Answer (sn 0) ld (· = 3) p) (hg : ∃ p, Answer (sn 0) ld (· ≤ 1) p) :
    SyncLinearCover.TreeStep (sn 0) (sn 8) N (j + 1) ld := by
  classical
  have a1 := hsn.lo
  have a2 := hsn.hi
  have a3 := hsn.div
  have hA := treeAt_of_ok h
  have hG := hsn.graph 8 le_rfl
  have hN := (h.rest ld (by rw [h.lead]; decide)).1
  have hgot := (h.rest2 ld (by rw [h.lead]; decide)).2
  obtain ⟨p, ⟨i, hi, g1, g2, g3⟩, hmin⟩ := answer_least hg
  obtain ⟨-, hvf, -, -, hall⟩ := hP
  have hu : ∃ u, (sn 0).hop b p = some u ∧ ¬ Own (sn 0) ((sn 0).reg ld).lab u := by
    rcases hall i hi with ⟨q, -⟩ | ⟨p', u, q1, -, -, q2, -, -, -, q3⟩
    · rw [g3] at q; cases q
    · obtain rfl : p = p' := Option.some.inj (g3.symm.trans q1)
      rcases (q3 hpr).2 with q | q | q
      · omega
      · omega
      · exact ⟨u, q2, q.2⟩
  obtain ⟨u, hu, hnO⟩ := hu
  -- nobody has the answer 3
  have hres : ∀ i, i = ld ∨ Mate (sn 0) ld i → ((sn 0).reg i).resp ≠ none → ((sn 0).reg i).res ≠ 3 := by
    intro i hi q1 q2
    rcases hall i hi with ⟨q, -⟩ | ⟨p', u, q3, -, -, -, -, q4, -, -⟩
    · exact q1 q
    · exact hf ⟨p', i, hi, q4.trans hpr, q2, q3⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = goReg ((sn 0).reg ld) p (revN ((sn 0).G.rev b) p) := ⟨_, rfl⟩
  have hgY : Gives (kidRec (some p)) Y := by rw [hY]; exact ⟨Or.inl rfl, rfl⟩
  have b1 : Y.id = ((sn 0).reg ld).id ∧ Y.lab = ((sn 0).reg ld).lab ∧ Y.role = .lead ∧ Y.N = N ∧ Y.mode = .expand ∧
      Y.probe = 0 ∧ Y.claim = 1 ∧ Y.scan = 1 ∧ Y.mv = some p ∧ Y.cmd = .setf ∧ Y.dmv = 0 ∧ Y.got = true := by
    rw [hY]; exact ⟨rfl, rfl, hL.role, hN, hE.mode, rfl, rfl, rfl, rfl, rfl, hdmv, rfl⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := b1
  have s1 := lead_round (Y' := Y) (r := 0) hsn (by omega) h.st h.cast h.lead hL.cmd b2 b1 fun co hco => by
    change leader _ _ { (sn 0).reg ld with T := T₀ } co 0 = ({ Y with T := T₀ }, none)
    rw [leader_expand (T := T₀) (by exact hN) rfl (by omega) (by exact hE.mode) (by decide)
      (by change ((sn 0).reg ld).probe ≠ 2; omega) (by exact hL.claim), expandStep_eq,
      ite_eq_right (by simp), ite_eq_left (by simp [hpr]), decide_go (p := p)]
    · unfold expTail
      rw [ite_eq_left (by simp [goReg]), hY]; rfl
    · intro c q1 q2 q3
      rcases (asked_iff h hco c).1 q1 with rfl | ⟨m, q4, rfl⟩
      · exact hres ld (Or.inl rfl) q2 q3
      · exact hres m (Or.inr q4) q2 q3
    · exact (asked_answer (q := (· ≤ 1)) h hco).2 ⟨i, hi, g1, g2, g3⟩
    · intro c x q1 q2 q3 q4
      exact hmin x ((asked_answer (q := (· ≤ 1)) h hco).1 ⟨c, q1, q2, q3, q4⟩)
  have h7 : St (sn 0) (sn 7) ((sn 0).reg ld).lab ld (put (sn 0) w (kidRec (some p))).reg (sn 0).pos b (T₀ + 7) 7 Y := by
    obtain ⟨q, g1, -, g3⟩ := trace_run (f := kidRec (some p)) hsn h hE.site hE.node b3 hgY.cmds.1 hgY.cmds.2 hgY.2
      (fun r co q1 q2 => leader_go (Y := { Y with T := T₀ + r }) (N := N) (T := T₀ + r) b4 rfl (by omega) b5 q2 b6 b7 b8)
      6 1 false (by omega) le_rfl s1
    obtain ⟨t1, t2⟩ := hit_some (sn 0) w
    have : q = true := by
      cases hc : w.2 with
      | false => exact g3 1 le_rfl (by omega) (t1 hc)
      | true => exact g3 4 (by omega) (by omega) (t2 hc).1
    subst this; exact g1
  -- round 7
  have hg7 := hsn.goods 7 (by omega)
  have hr' : (T₀ + 7) % 8 = 7 := by omega
  have hR := hsn.round 7 (by omega)
  have hG7 := hsn.graph 7 (by omega)
  have hrole7 : (sn 7).role ld = .lead := by unfold Snap.role; rw [h7.reg]; exact b3
  obtain ⟨hstl, hback⟩ := trace_stl hsn h hE.site hE.node h7 b3 hgY.cmds.1 hgY.cmds.2 hgY.2
  have h0' : TreeOk (put (sn 0) w (kidRec (some p))) N T₀ ((sn 0).reg ld).lab ld b := treeOk_put h
  have hlead : (sn 8).reg ld = { Y with claim := 3, mv := none, cmd := .no, dmv := 0, got := false, T := T₀ + 8 } ∧
      (sn 8).pos ld = u := by
    obtain ⟨co, hco, hreg, hpos⟩ := hR.step ld
    unfold outOf at hreg hpos
    have e : leader ((sn 0).G.degree b) (revN ((sn 0).G.rev b)) { Y with T := T₀ + 7 } co 7 =
        ({ Y with claim := 3, mv := none, cmd := .no, dmv := 0, got := false, T := T₀ + 7 }, some p) := by
      unfold leader
      rw [ite_eq_right (by simp [b6]), ite_eq_left (by rfl), ite_eq_right (by simp [b6])]
      have : newDep { Y with T := T₀ + 7 } = Y.dep := by unfold newDep; simp [b9, b11]
      dsimp only
      rw [this]
      simp only [b9, b5, b7]
      rfl
    rw [core_lead ((hg7 ld).lead hrole7) (by omega) (by omega), hr', h7.reg, h7.pos, hG7, e] at hreg hpos
    exact ⟨hreg, by rw [hpos, goTo_congr hG7]; exact goTo_hop hu⟩
  have hfree : ∀ m, Mate (sn 0) ld m → (Least (sn 0) ld m → (sn 8).reg m = { (sn 0).reg m with claim := 1, T := T₀ + 8 } ∧
        (sn 8).pos m = u) ∧
      (¬ Least (sn 0) ld m → (sn 8).reg m = { (sn 0).reg m with T := T₀ + 8 } ∧ (sn 8).pos m = b) := by
    intro m hm
    obtain ⟨q1, q2⟩ := (mate_def hA m).1 hm
    have hne : m ≠ ld := by intro g; rw [g, h.lead] at q1; cases q1
    have em : (put (sn 0) w (kidRec (some p))).reg m = (sn 0).reg m :=
      regs_free (f := kidRec (some p)) hE.site.1 true (by rw [show ((sn 0).reg m).role = .free from q1]; decide)
    obtain ⟨q3, q4⟩ := h7.mid.free m hne (by rw [em]; exact q1) (by rw [em]; exact q2)
    rw [em] at q3
    have q8 : (sn 0).pos m = b := (h.resting m hm).1
    obtain ⟨-, q6, q7⟩ := h.resting m hm
    have q5 := (h.rest m (by rw [q1]; decide)).2.2.1
    obtain ⟨co, hco, hreg, hpos⟩ := hR.step m
    have hc := hco.good hg7
    unfold outOf at hreg hpos
    have hfr : ((sn 7).reg m).role = .free := by rw [q3]; exact q1
    have hlead7 : ∀ c ∈ co, c.role = .lead → c.lab = ((sn 0).reg m).lab → c = { Y with T := T₀ + 7 } := by
      intro c hc' p1 p2
      obtain ⟨m', -, -, rfl⟩ := hco.mem.1 hc'
      have : m' = ld := by by_contra g; exact h7.mid.not_lead m' g p1 (p2.trans q2)
      rw [this]; exact h7.reg
    have e := free_go (deg := (sn 0).G.degree b) (rv := revN ((sn 0).G.rev b))
      (o := { (sn 0).reg m with T := T₀ + 7 }) (co := co) (q := some p) q5 q6
      (fun b hb => (good_cmd (hc b hb)).2) (fun c hc' p1 p2 => by
        rw [hlead7 c hc' p1 p2]; exact ⟨b10, b6, b7, b9⟩)
      ⟨_, hco.mem.2 ⟨ld, hne.symm, by rw [h7.pos, q4, q8], rfl⟩, hrole7, by
        rw [h7.reg]; exact b2.trans q2.symm⟩
    have hmf : minFree { (sn 0).reg m with T := T₀ + 7 } co = true ↔ Least (sn 0) ld m := by
      unfold minFree
      rw [Bool.not_eq_true', List.any_eq_false]
      constructor
      · intro g
        refine ⟨hm, fun m' hm' => ?_⟩
        by_contra hlt'
        obtain ⟨p1, p2⟩ := (mate_def hA m').1 hm'
        have hne' : m' ≠ ld := by intro g; rw [g, h.lead] at p1; cases p1
        have em' : (put (sn 0) w (kidRec (some p))).reg m' = (sn 0).reg m' :=
          regs_free (f := kidRec (some p)) hE.site.1 true (by rw [show ((sn 0).reg m').role = .free from p1]; decide)
        obtain ⟨p3, p4⟩ := h7.mid.free m' hne' (by rw [em']; exact p1) (by rw [em']; exact p2)
        rw [em'] at p3
        have p5 := (h.rest m' (by rw [p1]; decide)).2.2.1
        refine g ((sn 7).reg m') (hco.mem.2 ⟨m', fun e => hlt' (by rw [e]), ?_, rfl⟩) ?_
        · rw [p4, q4, q8]; exact (h.resting m' hm').1
        · rw [p3]
          simp only [mate, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
          exact ⟨⟨⟨p1, p2.trans q2.symm⟩, by simp [p5]⟩, by omega⟩
      · rintro ⟨-, g⟩ c hc' hcc
        obtain ⟨m', -, -, rfl⟩ := hco.mem.1 hc'
        simp only [mate, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcc
        obtain ⟨⟨⟨p1, p2⟩, -⟩, p3⟩ := hcc
        have hne' : m' ≠ ld := by intro g; rw [g] at p1; exact absurd (hrole7.symm.trans p1) (by decide)
        obtain ⟨p4, p5⟩ := h7.mid.of_free m' hne' p1 (p2.trans q2)
        have p4 := (put_role (S := sn 0) (w := w) (f := kidRec (some p)) m').symm.trans p4
        have p5 := (put_lab (S := sn 0) (w := w) (f := kidRec (some p)) m').symm.trans p5
        have := g m' ((mate_def hA m').2 ⟨p4, p5⟩)
        have hid := (slot_hist hsn 7 (by omega) m').1
        rw [hid] at p3
        have p3 : ((sn 0).reg m').id < ((sn 0).reg m).id := p3
        omega
    rw [core_free ((hg7 m).free hfr) hc (by omega) (by omega), hr', q3, q4, q8, hG7, e] at hreg hpos
    refine ⟨fun g => ?_, fun g => ?_⟩
    · rw [ite_eq_left (hmf.2 g)] at hreg hpos
      exact ⟨hreg, by rw [hpos, goTo_congr hG7]; exact goTo_hop hu⟩
    · rw [ite_eq_right (fun e => g (hmf.1 e))] at hreg hpos
      exact ⟨hreg, hpos⟩
  have hfr8 : ∀ m, Mate (sn 0) ld m → (sn 8).role m = .free ∧ Quiet ((sn 8).reg m) ∧ ((sn 8).reg m).probe ≠ 2 := by
    intro m hm
    obtain ⟨q1, q2⟩ := (mate_def hA m).1 hm
    have q3 := h.rest m (by rw [q1]; decide)
    have q4 := h.rest2 m (by rw [q1]; decide)
    have q5 := (h.resting m hm).2.1
    obtain ⟨g1, g2⟩ := hfree m hm
    unfold Snap.role
    by_cases g : Least (sn 0) ld m
    · rw [(g1 g).1]; exact ⟨q1, ⟨q3.2.2.1, q4.1, q3.2.2.2.2, q4.2⟩, q5⟩
    · rw [(g2 g).1]; exact ⟨q1, ⟨q3.2.2.1, q4.1, q3.2.2.2.2, q4.2⟩, q5⟩
  have hll : ((put (sn 0) w (kidRec (some p))).reg ld).lab = ((sn 0).reg ld).lab := put_lab ld
  have hS : Still8 (put (sn 0) w (kidRec (some p))) (sn 8) ((sn 0).reg ld).lab ld (T₀ + 8) := by
    refine ⟨fun i g1 g2 => hstl i ((put_role (S := sn 0) i).symm.trans g1) ((put_lab (S := sn 0) i).symm.trans g2),
      fun i g1 g2 => ?_, ?_, fun i g1 g2 g3 => ?_, fun i g => ?_⟩
    · have := hfr8 i ((mate_def hA i).2 ⟨(put_role i).symm.trans g1, (put_lab i).symm.trans g2⟩)
      exact ⟨this.1, this.2.1⟩
    · unfold Snap.role; rw [hlead.1]
      exact ⟨b3, (by rw [hY]; exact hL.transit : Y.transit = false), rfl, rfl, rfl⟩
    · have hne : i ≠ ld := by intro g; rw [g, h0'.lead] at g1; cases g1
      obtain ⟨-, g5⟩ := hback i hne g2 g3
      rw [show ((put (sn 0) w (kidRec (some p))).reg i).role = .neu from g1] at g5
      rcases g5 with g5 | g5 <;> cases g5
    · have := (slot_hist hsn 8 le_rfl i).2.2.1 ((put_role (S := sn 0) i) ▸ g)
      exact ⟨this.1, this.2.trans (put_lab i).symm⟩
  have hA' := treeAt_of_ok h0'
  have hM := hS.moved hA' hG
  have hmate : ∀ i, Mate (sn 8) ld i ↔ Mate (sn 0) ld i := fun i => (hS.mate_iff hA' i).trans (put_mate i)
  refine treeStep_put (w := w) (f := kidRec (some p)) hA rfl hG ?_
  have hY' : Y.t = ((sn 0).reg ld).t ∧ Y.s = ((sn 0).reg ld).s ∧ Y.added = ((sn 0).reg ld).added ∧
      Y.quota = ((sn 0).reg ld).quota ∧ Y.ev = .no ∧ Y.vf = ((sn 0).reg ld).vf ∧ Y.dep = ((sn 0).reg ld).dep ∧
      Y.down = ((sn 0).reg ld).down ∧ Y.off = ((sn 0).reg ld).off ∧ Y.clp = some p ∧
      Y.retp = some (revN ((sn 0).G.rev b) p) ∧ Y.ok = 0 := by
    rw [hY]; exact ⟨rfl, rfl, rfl, rfl, hE.ev, rfl, rfl, rfl, rfl, rfl, rfl, hL.ok⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := hY'
  have hown : ∀ x, OwnSite (sn 0) ((sn 0).reg ld).lab x → sitePos (sn 8) x = sitePos (sn 0) x ∧
      siteRec (sn 8) x = if x = w then kidRec (some p) (siteRec (sn 0) w) else siteRec (sn 0) x := by
    intro x hx
    obtain ⟨-, g2, g3⟩ := hM.own x ((put_ownSite x).2 hx)
    exact ⟨g3.trans (put_sitePos x), g2.trans (put_siteRec x)⟩
  have hsame : ∀ x, OwnSite (sn 8) ((sn 0).reg ld).lab x ↔ OwnSite (sn 0) ((sn 0).reg ld).lab x := by
    intro x
    constructor
    · intro g; obtain ⟨y, g1, rfl⟩ := hM.onto x g; exact (put_ownSite y).1 g1
    · intro g; exact (hM.own x ((put_ownSite x).2 g)).1
  have hownv : ∀ v, Own (sn 8) ((sn 0).reg ld).lab v ↔ Own (sn 0) ((sn 0).reg ld).lab v :=
    fun v => (hM.own_iff v).trans (put_own v)
  have hclo : ∀ v d, ClosedTo (sn 0) ((sn 0).reg ld).lab v d → ClosedTo (sn 8) ((sn 0).reg ld).lab v d := by
    intro v d g q hq
    obtain ⟨x, g1, g2⟩ := g q hq
    exact ⟨x, (hop_congr hG v q).trans g1, (hownv x).2 g2⟩
  refine Still8.next (T := T₀) (N := N) (l := ((sn 0).reg ld).lab) hS hA' hG (by rw [hlead.1]; exact c12) fun hF => ?_
  unfold LeadInv
  rw [hlead.1, hlead.2]
  dsimp only
  rw [b2, c1, c2, c5, c6, c11, b5]
  refine ⟨b, w, r, τ, (hsame w).2 hE.site, (hown w hE.site).1.trans hE.node, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ite_eq_left (Or.inr rfl)]
    exact ⟨_, rfl, (hop_congr hG u _).trans (hop_rev hu)⟩
  · rw [ite_eq_left (Or.inl rfl)]
    refine treeInv_congr (S := sn 0) (fix := none) (door := False) hG hsame (fun x hx => ?_)
      (fun g => by cases g) (fun _ x hx => ?_) hE.tree
    · obtain ⟨q1, q2⟩ := hown x hx
      refine ⟨q1, ?_⟩
      unfold kidOf
      dsimp only
      rw [q2]
      by_cases e : x = w
      · rw [ite_eq_left e, e]
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
        rw [ite_eq_left rfl]; exact hvf
      · rw [ite_eq_right e]
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
        rw [ite_eq_right (Ne.symm e)]
    · have hx := (hsame x).1 hx
      rw [(hown x hx).2]
      split
      · exact hE.tree.noDoors id w hE.site
      · exact hE.tree.noDoors id x hx
  · rw [ite_eq_right (by simp)]; exact hE.len
  · rw [ite_eq_right (by simp)]
    exact ((crew_congr hS.same).trans put_crew).trans hE.crew
  · unfold EventOk
    dsimp only
    exact ⟨hlt, hsm⟩
  · dsimp only
    unfold ExpandInv
    rw [hlead.1, hG]
    dsimp only
    rw [b2, c1, c3, c4, c9, c10, c11]
    refine ⟨c5, hE.cov, hE.quota, hadd, ⟨pre, v, post, hE.tour, hE.vsite, ⟨c7.trans hE.dep, c8.trans hE.down,
      fun g => absurd hv g⟩, fun z hz hz' => ?_, fun g => absurd hv g⟩,
      Or.inr ⟨hoff, by rw [b8], hclo _ _ hcl, Or.inr ⟨b6, p, u, rfl, ?_, rfl, (hop_congr hG b p).trans hu, Or.inl ?_⟩⟩⟩
    · obtain ⟨x, g1, g2⟩ := hE.closed z hz hz'
      have hzt : z ∈ τ.tour := by rw [hE.tour]; simp [hz]
      exact ⟨x, (hown _ (tour_own hE.tree hzt).1).1.trans g1, hclo _ _ g2⟩
    · rw [(hown w hE.site).2, ite_eq_left rfl]; rfl
    · unfold ClaimAway
      rw [hlead.1]
      dsimp only
      refine ⟨rfl, c12, hlead.2, by rw [b2]; exact fun g => hnO ((hownv u).1 g),
        fun i hi => (hfr8 i ((hmate i).1 hi)).2.2, fun hex => ?_⟩
      obtain ⟨m, hm⟩ := least_exists (S := sn 0) (ld := ld) (by obtain ⟨i, hi⟩ := hex; exact ⟨i, (hmate i).1 hi⟩)
      obtain ⟨g1, g2⟩ := (hfree m hm.1).1 hm
      refine ⟨m, (hmate m).2 hm.1, g2, by rw [g1]; exact Nat.one_ne_zero, fun i' hi' hne => ?_⟩
      have hi' := (hmate i').1 hi'
      have hnl : ¬ Least (sn 0) ld i' := fun g => hne (h.ids i' m (le_antisymm (g.2 m hm.1) (hm.2 i' hi')))
      obtain ⟨g3, g4⟩ := (hfree i' hi').2 hnl
      exact ⟨g4, by rw [g3]; exact (h.resting i' hi').2.2⟩
end

section
/-! ## A new first child -/

/-- The tree with the new leaf `c` as the first child of `w`. -/
def graft (w c : Site k) : Kids (Site k) → Kids (Site k)
  | .nil => .nil
  | .node x a b => .node x (if x = w then .node c .nil (graft w c a) else graft w c a) (graft w c b)

variable {w c : Site k}

theorem graft_mem (F : Kids (Site k)) (x : Site k) :
    x ∈ (graft w c F).sites ↔ x ∈ F.sites ∨ (x = c ∧ w ∈ F.sites) := by
  induction F with
  | nil => simp [graft, Kids.sites]
  | node y a b iha ihb =>
    unfold graft
    by_cases h : y = w
    · subst h
      simp only [ite_true, Kids.sites, List.mem_cons, List.mem_append, iha, ihb, List.nil_append]
      constructor
      · rintro (g | (g | g | ⟨g, -⟩) | g | ⟨g, -⟩)
        · exact Or.inl (Or.inl g)
        · exact Or.inr ⟨g, by simp⟩
        · exact Or.inl (Or.inr (Or.inl g))
        · exact Or.inr ⟨g, by simp⟩
        · exact Or.inl (Or.inr (Or.inr g))
        · exact Or.inr ⟨g, by simp⟩
      · rintro ((g | g | g) | ⟨g, -⟩)
        · exact Or.inl g
        · exact Or.inr (Or.inl (Or.inr (Or.inl g)))
        · exact Or.inr (Or.inr (Or.inl g))
        · exact Or.inr (Or.inl (Or.inl g))
    · simp only [ite_eq_right h, Kids.sites, List.mem_cons, List.mem_append, iha, ihb, Ne.symm h, false_or]
      tauto

theorem graft_none (F : Kids (Site k)) (h : w ∉ F.sites) : graft w c F = F := by
  induction F with
  | nil => rfl
  | node y a b iha ihb =>
    simp only [Kids.sites, List.mem_cons, List.mem_append, not_or] at h
    unfold graft
    rw [ite_eq_right (Ne.symm h.1), iha h.2.1, ihb h.2.2]

/-- The sites of the new tree are the old ones and `c`. -/
theorem graft_perm (F : Kids (Site k)) (hn : F.sites.Nodup) (hw : w ∈ F.sites) :
    (graft w c F).sites.Perm (c :: F.sites) := by
  induction F with
  | nil => cases hw
  | node y a b iha ihb =>
    simp only [Kids.sites, List.nodup_cons, List.nodup_append, List.mem_append, not_or] at hn
    obtain ⟨⟨n1, n2⟩, n3, n4, n5⟩ := hn
    unfold graft
    by_cases h : y = w
    · subst h
      rw [ite_eq_left rfl, graft_none a n1, graft_none b n2]
      simp only [Kids.sites, List.nil_append, List.cons_append]
      exact List.Perm.swap _ _ _
    · rw [ite_eq_right h]
      simp only [Kids.sites, List.mem_cons, List.mem_append, Ne.symm h, false_or] at hw ⊢
      refine List.Perm.trans (List.Perm.cons _ ?_) (List.Perm.swap _ _ _)
      rcases hw with g | g
      · have : w ∉ b.sites := fun g' => n5 w g w g' rfl
        rw [graft_none b this]
        exact (iha n3 g).append_right _
      · have : w ∉ a.sites := fun g' => n5 w g' w g rfl
        rw [graft_none a this]
        exact ((ihb n4 g).append_left _).trans List.perm_middle

theorem walk_first (F : Kids (Site k)) : ∀ y d, ∀ v ∈ F.walk y d, v.came = none → v.site ∈ F.sites := by
  induction F with
  | nil => intro y d v hv; cases hv
  | node x a b iha ihb =>
    intro y d v hv hc
    simp only [Kids.walk, List.mem_cons, List.mem_append] at hv
    simp only [Kids.sites, List.mem_cons, List.mem_append]
    rcases hv with rfl | hv | rfl | hv
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (iha _ _ v hv hc))
    · cases hc
    · exact Or.inr (Or.inr (ihb _ _ v hv hc))

/-- Up to the first visit of `w` the tour is the same. -/
theorem graft_walk (F : Kids (Site k)) : ∀ y d (pre post : List (Visit (Site k))) (v : Visit (Site k)),
    F.sites.Nodup → F.walk y d = pre ++ v :: post → v.site = w → v.came = none →
    ∃ post', (graft w c F).walk y d = pre ++ v :: post' := by
  induction F with
  | nil => intro y d pre post v _ h; simp [Kids.walk] at h
  | node x a b iha ihb =>
    intro y d pre post v hn h hv hc
    simp only [Kids.sites, List.nodup_cons, List.nodup_append, List.mem_append, not_or] at hn
    obtain ⟨⟨n1, n2⟩, n3, n4, n5⟩ := hn
    unfold graft
    simp only [Kids.walk] at h ⊢
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      exact ⟨_, by rw [h.1, List.nil_append]⟩
    | cons z pre =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨h0, h⟩ := h
      rcases List.append_eq_append_iff.1 h with ⟨m, g1, g2⟩ | ⟨m, g1, g2⟩
      · -- `v` is in the walk of `b`
        cases m with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at g2
          rw [← g2.1] at hc; cases hc
        | cons z' m =>
          simp only [List.cons_append, List.cons.injEq] at g2
          obtain ⟨g2, g3⟩ := g2
          have hb : w ∈ b.sites := by
            rw [← hv]; exact walk_first b y d v (by rw [g3]; simp) hc
          have ha : w ∉ a.sites := fun g' => n5 w g' w hb rfl
          have hx : x ≠ w := fun e => n2 (e ▸ hb)
          obtain ⟨post', g4⟩ := ihb y d m post v n4 g3 hv hc
          refine ⟨post', ?_⟩
          rw [ite_eq_right hx, graft_none a ha, g4, g1, h0, ← g2]
          simp
      · -- `v` is in the walk of `a`
        cases m with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at g2
          rw [g2.1] at hc; cases hc
        | cons z' m =>
          simp only [List.cons_append, List.cons.injEq] at g2
          obtain ⟨rfl, g3⟩ := g2
          have ha : w ∈ a.sites := by
            rw [← hv]; exact walk_first a x (d + 1) v (by rw [g1]; simp) hc
          have hx : x ≠ w := fun e => n1 (e ▸ ha)
          obtain ⟨post', g4⟩ := iha x (d + 1) pre m v n3 g1 hv hc
          refine ⟨post' ++ ⟨y, d, some x⟩ :: (graft w c b).walk y d, ?_⟩
          rw [ite_eq_right hx, g4, h0]
          simp

theorem graft_tour (F : Kids (Site k)) {pre post : List (Visit (Site k))} {v : Visit (Site k)}
    (hn : F.sites.Nodup) (h : F.tour = pre ++ v :: post) (hv : v.site = w) (hc : v.came = none) :
    ∃ post', (graft w c F).tour = pre ++ v :: post' := by
  cases F with
  | nil => simp [Kids.tour] at h
  | node x a b =>
    simp only [Kids.sites, List.nodup_cons, List.nodup_append, List.mem_append, not_or] at hn
    obtain ⟨⟨n1, n2⟩, n3, n4, n5⟩ := hn
    unfold graft
    simp only [Kids.tour] at h ⊢
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      exact ⟨_, by rw [h.1, List.nil_append]⟩
    | cons z pre =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨h0, h⟩ := h
      have ha : w ∈ a.sites := by rw [← hv]; exact walk_first a x 0 v (by rw [h]; simp) hc
      have hx : x ≠ w := fun e => n1 (e ▸ ha)
      obtain ⟨post', g4⟩ := graft_walk (c := c) a x 0 pre post v n3 h hv hc
      exact ⟨post', by rw [ite_eq_right hx, g4, h0]; rfl⟩

theorem covered_graft {τ : Kids (Site k)} (hn : τ.sites.Nodup) (hw : w ∈ τ.sites) (hc : c.2 = false) :
    covered (graft w c τ) = covered τ := by
  unfold covered
  rw [((graft_perm τ hn hw).filter _).length_eq, List.filter_cons_of_neg (by simp [hc])]

variable {S S' : Snap n D k} {l : ℕ} {o : Option ℕ} {p : ℕ} {b u : Fin n}

/-- The pointers after the new leaf has been taken in: `w` had the pending port `p`, and `o` is the first
child that the tree has without it. -/
theorem rep_graft (hG : S'.G = S.G) (hwp : sitePos S w = some b) (hu : S.hop b p = some u)
    (hkw : (siteRec S w).kid = some p) (hcp : sitePos S' c = some u)
    (hc1 : (siteRec S' c).par = some (revN (S.G.rev b) p)) (hc2 : (siteRec S' c).kid = none)
    (hc3 : (siteRec S' c).sib = o) (F : Kids (Site k)) : ∀ y q,
    (∀ x, x = y ∨ x ∈ F.sites → sitePos S' x = sitePos S x ∧ siteRec S' x = siteRec S x) →
    Rep S (some (w, o)) y q F → Rep S' none y q (graft w c F) := by
  induction F with
  | nil => intro y q _ h; exact h
  | node x a b' iha ihb =>
    intro y q hs h
    obtain ⟨p', v, u', h1, h2, h3, h4, h5, h6, h7⟩ := h
    obtain ⟨gy1, -⟩ := hs y (Or.inl rfl)
    obtain ⟨gx1, gx2⟩ := hs x (Or.inr (by simp [Kids.sites]))
    have ra := iha x _ (fun z hz => hs z (Or.inr (by
        rcases hz with rfl | hz
        · simp [Kids.sites]
        · simp [Kids.sites, hz]))) h6
    refine ⟨p', v, u', h1, gy1.trans h2, (hop_congr hG v p').trans h3, gx1.trans h4,
      by rw [gx2, hG]; exact h5, ?_, ?_⟩
    · by_cases e : x = w
      · subst e
        rw [ite_eq_left rfl]
        have e1 : kidOf S' none x = some p := by unfold kidOf; dsimp only; rw [gx2]; exact hkw
        rw [e1]
        refine ⟨p, b, u, rfl, gx1.trans hwp, (hop_congr hG b p).trans hu, hcp, by rw [hG]; exact hc1, hc2, ?_⟩
        rw [hc3]
        have e2 : kidOf S (some (x, o)) x = o := by simp [kidOf]
        rw [e2] at ra; exact ra
      · rw [ite_eq_right e]
        have e2 : kidOf S (some (w, o)) x = kidOf S' none x := by
          unfold kidOf; dsimp only; rw [ite_eq_right (Ne.symm e), gx2]
        rw [← e2]; exact ra
    · rw [gx2]
      exact ihb y _ (fun z hz => hs z (by
        rcases hz with rfl | hz
        · exact Or.inl rfl
        · exact Or.inr (by simp [Kids.sites, hz]))) h7

/-- **The tree with the new leaf.** -/
theorem treeInv_graft {r : Site k} {τ : Kids (Site k)} (hG : S'.G = S.G) (hT : TreeInv S l (some (w, o)) False r τ)
    (hw : OwnSite S l w) (hwp : sitePos S w = some b) (hu : S.hop b p = some u)
    (hkw : (siteRec S w).kid = some p) (hcp : sitePos S' c = some u) (hcn : ¬ OwnSite S l c)
    (hcr : siteRec S' c = { par := some (revN (S.G.rev b) p), sib := o })
    (hsame : ∀ x, OwnSite S' l x ↔ OwnSite S l x ∨ x = c)
    (hs : ∀ x, OwnSite S l x → sitePos S' x = sitePos S x ∧ siteRec S' x = siteRec S x) :
    TreeInv S' l none False r (graft w c τ) := by
  obtain ⟨a, ha, hrep⟩ := hT.shape
  have hwτ : w ∈ τ.sites := (hT.all w).2 hw
  have hin : ∀ x, x = r ∨ x ∈ a.sites → OwnSite S l x := by
    intro x hx; refine (hT.all x).1 ?_; rw [ha]; simpa [Kids.sites] using hx
  have hr := hin r (Or.inl rfl)
  have hperm := graft_perm (c := c) τ hT.nodup hwτ
  have ra := rep_graft (c := c) hG hwp hu hkw hcp (by rw [hcr]) (by rw [hcr]) (by rw [hcr]) a r _
    (fun x hx => hs x (hin x hx)) hrep
  refine ⟨⟨if r = w then .node c .nil (graft w c a) else graft w c a, by rw [ha]; rfl, ?_⟩,
    by rw [(hs r hr).2]; exact hT.rootRec, fun x h1 h2 => ?_, fun x => ?_, ?_, fun x h1 => ?_, fun g => g.elim,
    fun _ x h1 => ?_⟩
  · by_cases e : r = w
    · subst e
      rw [ite_eq_left rfl]
      have e1 : kidOf S' none r = some p := by unfold kidOf; dsimp only; rw [(hs r hr).2]; exact hkw
      rw [e1]
      refine ⟨p, b, u, rfl, (hs r hr).1.trans hwp, (hop_congr hG b p).trans hu, hcp, by rw [hcr, hG], ?_, ?_⟩
      · change kidOf S' none c = none
        unfold kidOf; dsimp only; rw [hcr]
      · rw [hcr]
        have e2 : kidOf S (some (r, o)) r = o := by simp [kidOf]
        rw [e2] at ra; exact ra
    · rw [ite_eq_right e]
      have e2 : kidOf S (some (w, o)) r = kidOf S' none r := by
        unfold kidOf; dsimp only; rw [ite_eq_right (Ne.symm e), (hs r hr).2]
      rw [← e2]; exact ra
  · rcases (hsame x).1 h1 with g | rfl
    · rw [(hs x g).2] at h2; exact hT.oneRoot x g h2
    · rw [hcr] at h2; cases h2
  · rw [graft_mem, hT.all, hsame]; simp [hwτ]
  · rw [hperm.nodup_iff, List.nodup_cons]
    exact ⟨fun g => hcn ((hT.all c).1 g), hT.nodup⟩
  · rcases (hsame x).1 h1 with g | rfl
    · rw [(hs x g).2]; exact hT.plain x g
    · rw [hcr]; exact ⟨rfl, rfl, rfl⟩
  · rcases (hsame x).1 h1 with g | rfl
    · rw [(hs x g).2]; exact hT.noDoors id x g
    · rw [hcr]
end

section
/-! ## The claim slot: the rounds 0 to 4 -/

variable {sn : ℕ → Snap n D k} {N T₀ j r : ℕ} {ld : Fin k} {b u : Fin n} {q : ℕ} {Y Y' : Reg} {S : Snap n D k}
  {T : ℕ}

/-- The leader and its robots at the beginning of a slot with `claim = 3`: the leader and the claimer, if
there is an unsettled robot, are at `u`, and the others at `b`. -/
structure Claims (S : Snap n D k) (N T : ℕ) (ld : Fin k) (b u : Fin n) (q : ℕ) : Prop where
  tree : TreeAt S N T (S.reg ld).lab ld
  claim : (S.reg ld).claim = 3
  ok : (S.reg ld).ok = 0
  probe : (S.reg ld).probe = 0
  mode : (S.reg ld).mode = .expand
  scan : (S.reg ld).scan ≤ 1
  dmv : (S.reg ld).dmv = 0
  retp : (S.reg ld).retp = some q
  pos : S.pos ld = u
  hop : S.hop u q = some b
  new : ¬ Own S (S.reg ld).lab u
  ne : b ≠ u
  away : ∀ i, Mate S ld i → (S.reg i).probe ≠ 2
  mates : ∀ i, Mate S ld i → S.pos i ≠ u → S.pos i = b ∧ (S.reg i).claim = 0
  one : ∀ i i', Mate S ld i → Mate S ld i' → S.pos i = u → S.pos i' = u → i = i'
  some : (∃ i, Mate S ld i) → ∃ i, Mate S ld i ∧ S.pos i = u
  takes : ∀ i, Mate S ld i → S.pos i = u → (S.reg i).claim ≠ 0

/-- The robots of the tree at `u`. -/
def AtU (S : Snap n D k) (ld : Fin k) (u : Fin n) (i : Fin k) : Prop := i = ld ∨ (Mate S ld i ∧ S.pos i = u)

theorem Claims.cast (h : Claims S N T ld b u q) {X : Fin k → Prop} (hX : ∀ i, AtU S ld u i → X i) :
    Cast N (S.reg ld).lab X S.reg := by
  refine ⟨fun i _ h2 h3 => ?_, fun i h1 h2 h3 => ?_⟩
  · obtain ⟨h4, h5, h6, h7, h8⟩ := h.tree.rest i (by unfold Snap.role; rw [h2]; decide)
    obtain ⟨h9, h10, h11⟩ := h.tree.home i h2
    refine ⟨h2, h7, h9, h8, ?_, fun h12 => ?_, h4⟩
    · split
      · rfl
      · rename_i g; rw [h11, ite_eq_right g]
    · rw [h11, ite_eq_left h12]; exact Or.inl rfl
  · have hm := (mate_def h.tree i).2 ⟨h2, h3⟩
    have hp : S.pos i ≠ u := fun g => h1 (hX i (Or.inr ⟨hm, g⟩))
    exact ⟨(h.tree.rest i (by unfold Snap.role; rw [h2]; decide)).2.2.1, h.away i hm, (h.mates i hm hp).2⟩

theorem obeyed_none (P : Prop) [Decidable P] {L : Reg} (h : L.cmd = .no ∨ L.cmd = .take) (B : Reg) (r : ℕ) :
    obeyed P L B r = B := by
  unfold obeyed; split
  · exact wr_id _ (recOf_none h) B
  · rfl

/-- The tree before round `r` of the claim slot; `Y` is the register of the leader. -/
structure Cst (S S' : Snap n D k) (ld : Fin k) (u : Fin n) (T r : ℕ) (Y : Reg) : Prop where
  mid : Mid S S' (S.reg ld).lab (AtU S ld u) S.reg S.pos T r
  reg : S'.reg ld = { Y with T := T }
  pos : S'.pos ld = u
  lab : Y.lab = (S.reg ld).lab
  mate : ∀ i, Mate S ld i → S.pos i = u → S'.reg i = { S.reg i with T := T } ∧ S'.pos i = u

theorem Claims.mate_ne (h : Claims S N T ld b u q) {i : Fin k} (hi : Mate S ld i) : i ≠ ld := by
  intro g
  have := ((mate_def h.tree i).1 hi).1
  rw [g, h.tree.lead] at this; cases this

theorem Claims.start (h : Claims S N T ld b u q) : Cst S S ld u T 0 (S.reg ld) := by
  have ht : ∀ i, S.role i ≠ .neu → S.reg i = { S.reg i with T := T } := by
    intro i hi
    have := (h.tree.rest i hi).2.1
    cases hr : S.reg i; rw [hr] at this; simp only at this; rw [this]
  refine ⟨⟨fun i _ h2 h3 => ⟨?_, ?_⟩, fun i _ h2 h3 => ⟨ht i (by unfold Snap.role; rw [h2]; decide), rfl⟩,
    fun i h1 h2 h3 => ⟨h3, ?_⟩⟩, ht ld (by rw [h.tree.lead]; decide), h.pos, rfl,
    fun i hi hp => ⟨ht i (by rw [((mate_def h.tree i).1 hi).1]; decide), hp⟩⟩
  · have h4 := ht i (by unfold Snap.role; rw [h2]; decide)
    have h5 := (h.tree.home i h2).1
    unfold midReg
    have : (if (S.reg i).two then hereAt 0 else (S.reg i).here) = (S.reg i).here := by
      split
      · rw [h5]; rfl
      · rfl
    rw [this]; exact h4
  · unfold midPos; split <;> rfl
  · cases h4 : S.role i with
    | neu => exact absurd h4 h2
    | stl => exact Or.inl h4
    | free => exact Or.inr h4
    | lead => exact absurd (Or.inl (h.tree.only i h4 h3)) h1

/-- An unsettled robot waits in the rounds 0 to 6, unless it has to settle. -/
theorem free_hold {deg : ℕ} {rv : ℕ → ℕ} {o : Reg} {co : List Reg} {r : ℕ} (h1 : o.transit = false)
    (h2 : o.probe ≠ 2) (hr : r < 7) (hw : ∀ b ∈ co, b.walk = false)
    (hq : ∀ b ∈ co, b.role = .lead → b.lab = o.lab → b.cmd ≠ .unpair ∧ (b.cmd = .take → o.claim = 0)) :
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
  split
  · rfl
  · rename_i b hb
    have h5 := List.mem_of_find?_eq_some hb
    have h6 := List.find?_some hb
    simp only [hw b h5, Bool.false_and, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at h6
    rw [ite_eq_right (by simp [hw b h5])]
    obtain ⟨g1, g2⟩ := hq b h5 h6.1 h6.2
    unfold follow
    have h7 : (b.cmd == .take && o.claim != 0) = false := by
      by_cases g : b.cmd = .take
      · simp [g2 g]
      · simp [g]
    have h8 : (b.cmd == .unpair && minFree o co) = false := by simp [g1]
    simp only [h7, h8, Bool.false_and, Bool.false_eq_true, ite_false]
    rw [ite_eq_right (by simp; omega)]

/-- The robot `ld` is the only one of its tree with a command. -/
theorem Cst.only (h : Claims (sn 0) N T₀ ld b u q) (hC : Cst (sn 0) (sn r) ld u T r Y)
    (hrole : Y.role = .lead) (hcmd : Y.cmd = .no) :
    Only (sn r) ((sn 0).reg ld).lab (AtU (sn 0) ld u) ld u { Y with T := T } := by
  refine ⟨Or.inl rfl, hC.reg, hC.pos, hrole, hC.lab, Or.inl hcmd, fun i hi hne _ _ => ?_,
    fun g => by rw [show ({ Y with T := T } : Reg).cmd = Y.cmd from rfl, hcmd] at g; cases g⟩
  obtain ⟨g1, g2⟩ := hi.resolve_left hne
  obtain ⟨g3, -⟩ := hC.mate i g1 g2
  have g4 := ((mate_def h.tree i).1 g1).1
  unfold Snap.role
  rw [g3]
  exact ⟨(h.tree.rest i (by rw [g4]; decide)).2.2.2.2, fun g => by exact absurd (g4.symm.trans g) (by decide),
    fun g => by exact absurd (g4.symm.trans g) (by decide)⟩

/-- One of the rounds 0 to 6 of the claim slot, before the leader gives a command. -/
theorem Cst.step (hsn : SlotRun sn N T₀) (h : Claims (sn 0) N T₀ ld b u q) (hr : r < 7)
    (hC : Cst (sn 0) (sn r) ld u (T₀ + r) r Y) (hrole : Y.role = .lead) (hcmd : Y.cmd = .no)
    (hlab : Y'.lab = ((sn 0).reg ld).lab) (hid : Y'.id = Y.id)
    (hY : ∀ co, CoOf (sn r) ld co → ∀ deg rv, leader deg rv { Y with T := T₀ + r } co r =
      ({ Y' with T := T₀ + r }, none)) :
    Cst (sn 0) (sn (r + 1)) ld u (T₀ + (r + 1)) (r + 1) Y' := by
  classical
  have h1 := hsn.lo
  have h2 := hsn.hi
  have h3 := hsn.div
  have hg := hsn.goods r (by omega)
  have hr' : (T₀ + r) % 8 = r := by omega
  have hR := hsn.round r (by omega)
  have hO := hC.only h hrole hcmd
  have hm := (obey_mid (T := T₀ + r) (B' := (sn 0).reg) hR (hsn.graph r (by omega)) hg (by omega) (by omega) hr' hr
    hC.mid (h.cast fun _ => id) hO (fun i _ _ _ => (obeyed_none _ (Or.inl hcmd) _ _).symm) fun i _ => rfl).1
  refine ⟨hm, ?_, ?_, hlab, fun i hi hp => ?_⟩
  · obtain ⟨co, hco, hreg, hpos⟩ := hR.step ld
    have hl : ((sn r).reg ld).role = .lead := by rw [hC.reg]; exact hrole
    unfold outOf at hreg hpos
    rw [core_lead (T := T₀ + r) (N := N) ((hg ld).lead hl) (by omega) (by omega), hr', hC.reg, hY co hco] at hreg hpos
    rw [hreg]
    change ({ Y' with T := T₀ + r + 1, id := Y.id } : Reg) = _
    rw [← hid]; rfl
  · obtain ⟨co, hco, hreg, hpos⟩ := hR.step ld
    have hl : ((sn r).reg ld).role = .lead := by rw [hC.reg]; exact hrole
    unfold outOf at hreg hpos
    rw [core_lead (T := T₀ + r) (N := N) ((hg ld).lead hl) (by omega) (by omega), hr', hC.reg, hY co hco] at hreg hpos
    exact hpos.trans hC.pos
  · obtain ⟨co, hco, hreg, hpos⟩ := hR.step i
    have hc := hco.good hg
    obtain ⟨g1, g2⟩ := hC.mate i hi hp
    obtain ⟨g3, g4⟩ := (mate_def h.tree i).1 hi
    have hfr : ((sn r).reg i).role = .free := by rw [g1]; exact g3
    unfold outOf at hreg hpos
    rw [core_free ((hg i).free hfr) hc (by omega) (by omega), hr', g1] at hreg hpos
    rw [free_hold (o := { (sn 0).reg i with T := T₀ + r }) (h.tree.rest i (by rw [g3]; decide)).2.2.1 (h.away i hi) hr
      (fun b hb => (good_cmd (hc b hb)).2) (fun c hc' h7 h8 => by
        obtain ⟨m, -, -, rfl⟩ := hco.mem.1 hc'
        have := hO.one hC.mid m h7 (h8.trans g4)
        rw [this, hC.reg, show ({ Y with T := T₀ + r } : Reg).cmd = Y.cmd from rfl, hcmd]
        exact ⟨by decide, fun g => by cases g⟩)] at hreg hpos
    exact ⟨hreg, hpos.trans g2⟩

theorem leader_claim3 {deg : ℕ} {rv : ℕ → ℕ} {co : List Reg} (hN : Y.N = N) (hT : Y.T = T) (h1 : T < L0 N)
    (hm : Y.mode = .expand) (hr : r < 7) (hp : Y.probe = 0) (hc : Y.claim = 3) :
    leader deg rv Y co r = (claimAway Y co r, none) := by
  unfold leader
  rw [ite_eq_right (by simp [hp]), ite_eq_right (by simp; omega)]
  dsimp only
  rw [leader_start hN hT h1 (by rw [hm]; decide), ite_eq_left (by simp [hc])]

/-- Some settled robot is at one of its homes, which is `u`. -/
def Held (S : Snap n D k) (u : Fin n) : Prop := ∃ i, holder (S.reg i) = true ∧ S.pos i = u

/-- **The leader `ld` loses the node** at which it stands: somebody holds it, at the beginning of the slot
or in round 4, or another leader with a smaller label claims it as well. -/
def Lost (S S₄ : Snap n D k) (ld : Fin k) : Prop :=
  Held S (S.pos ld) ∨ Held S₄ (S.pos ld) ∨
    ∃ i, S₄.role i = .lead ∧ S₄.pos i = S.pos ld ∧ (S₄.reg i).claim = 3 ∧ (S₄.reg i).lab < (S.reg ld).lab

theorem held_iff {co : List Reg} (hco : CoOf S ld co) (hl : (S.reg ld).role = .lead) :
    co.any holder = true ↔ Held S (S.pos ld) := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨c, h1, h2⟩
    obtain ⟨i, -, h3, rfl⟩ := hco.mem.1 h1
    exact ⟨i, h2, h3⟩
  · rintro ⟨i, h1, h2⟩
    refine ⟨_, hco.mem.2 ⟨i, fun e => ?_, h2, rfl⟩, h1⟩
    have := holder_role h1
    rw [e, hl] at this; cases this

open Classical in
/-- **The rounds 0 to 3**: the leader keeps in mind whether somebody held the node in round 0. -/
theorem claim_four (hsn : SlotRun sn N T₀) (h : Claims (sn 0) N T₀ ld b u q) :
    Cst (sn 0) (sn 4) ld u (T₀ + 4) 4 { (sn 0).reg ld with ok := if Held (sn 0) u then 3 else 0 } := by
  have h2 := hsn.hi
  have hN := (h.tree.rest ld (by rw [h.tree.lead]; decide)).1
  have hcmd := (h.tree.rest ld (by rw [h.tree.lead]; decide)).2.2.2.2
  have s1 : Cst (sn 0) (sn 1) ld u (T₀ + 1) 1 { (sn 0).reg ld with ok := if Held (sn 0) u then 3 else 0 } := by
    refine h.start.step (r := 0) hsn h (by omega) h.tree.lead hcmd rfl rfl fun co hco deg rv => ?_
    rw [leader_claim3 (N := N) (T := T₀ + 0) (by exact hN) rfl (by omega) (by exact h.mode) (by omega)
      (by exact h.probe) (by exact h.claim), away_other (by decide)]
    have e : (0 = 0 ∧ co.any holder = true) ↔ Held (sn 0) u := by
      rw [held_iff hco h.tree.lead, h.pos]; simp
    refine Prod.ext (congrArg (fun o => ({ (sn 0).reg ld with ok := o, T := T₀ + 0 } : Reg)) ?_) rfl
    by_cases g : Held (sn 0) u
    · exact (ite_eq_left (e.2 g)).trans (ite_eq_left g).symm
    · exact ((ite_eq_right fun x => g (e.1 x)).trans h.ok).trans (ite_eq_right g).symm
  have st : ∀ r, 0 < r → r < 4 →
      Cst (sn 0) (sn r) ld u (T₀ + r) r { (sn 0).reg ld with ok := if Held (sn 0) u then 3 else 0 } →
      Cst (sn 0) (sn (r + 1)) ld u (T₀ + (r + 1)) (r + 1)
        { (sn 0).reg ld with ok := if Held (sn 0) u then 3 else 0 } := by
    intro r g1 g2 g3
    refine g3.step hsn h (by omega) h.tree.lead hcmd rfl rfl fun co hco deg rv => ?_
    rw [leader_claim3 (N := N) (T := T₀ + r) (by exact hN) rfl (by omega) (by exact h.mode) (by omega)
      (by exact h.probe) (by exact h.claim), away_other (by omega)]
    exact Prod.ext (congrArg (fun o => ({ (sn 0).reg ld with ok := o, T := T₀ + r } : Reg))
      (ite_eq_right fun g => absurd g.1 (by omega))) rfl
  exact st 3 (by omega) (by omega) (st 2 (by omega) (by omega) (st 1 (by omega) (by omega) s1))

/-- What the leader sees in round 4. -/
theorem beaten_iff (h : Claims (sn 0) N T₀ ld b u q) {o : ℕ} (ho : o = 3 ↔ Held (sn 0) u)
    (hC : Cst (sn 0) (sn 4) ld u T 4 { (sn 0).reg ld with ok := o }) {co : List Reg} (hco : CoOf (sn 4) ld co) {t : ℕ} :
    Beaten { (sn 0).reg ld with ok := o, T := t } co ↔ Lost (sn 0) (sn 4) ld := by
  have hl : ((sn 4).reg ld).role = .lead := by rw [hC.reg]; exact h.tree.lead
  unfold Beaten Lost
  rw [h.pos, ← ho]
  refine or_congr Iff.rfl (or_congr ?_ ?_)
  · have := held_iff hco hl
    rw [List.any_eq_true, hC.pos] at this; exact this
  · constructor
    · rintro ⟨c, g1, g2, g3, g4⟩
      obtain ⟨i, -, g5, rfl⟩ := hco.mem.1 g1
      exact ⟨i, g2, g5.trans hC.pos, g3, g4⟩
    · rintro ⟨i, g2, g5, g3, g4⟩
      refine ⟨_, hco.mem.2 ⟨i, fun e => ?_, g5.trans hC.pos.symm, rfl⟩, g2, g3, g4⟩
      rw [e, hC.reg] at g4; exact absurd g4 (lt_irrefl _)
end

section
/-! ## The claim slot: the node is lost -/

variable {sn : ℕ → Snap n D k} {N T₀ j r : ℕ} {ld : Fin k} {b u : Fin n} {q : ℕ} {Y Y' : Reg} {S : Snap n D k}
  {T : ℕ}

/-- After round 4 the leader waits for round 7. -/
theorem leader_two {deg : ℕ} {rv : ℕ → ℕ} {co : List Reg} (hN : Y.N = N) (hT : Y.T = T) (h1 : T < L0 N)
    (hm : Y.mode = .expand) (hr : r < 7) (hr5 : 5 ≤ r) (hp : Y.probe = 0) (hc : Y.claim = 2) :
    leader deg rv Y co r = (Y, none) := by
  unfold leader
  rw [ite_eq_right (by simp [hp]), ite_eq_right (by simp; omega)]
  dsimp only
  rw [leader_start hN hT h1 (by rw [hm]; decide), ite_eq_right (by simp [hc]), ite_eq_right (by simp [hc]), hm]
  dsimp only
  rw [expand_none hp (rd_got (Or.inr ⟨by omega, by omega⟩))]

/-- Round 7: the leader goes back. -/
theorem leader_back {deg : ℕ} {rv : ℕ → ℕ} {co : List Reg} (hm : Y.mode = .expand) (hp : Y.probe = 0)
    (hc : Y.claim = 2) (hd : Y.dmv = 0) :
    leader deg rv Y co 7 = ({ Y with claim := 4, mv := none, cmd := .no, dmv := 0, got := false }, Y.mv) := by
  unfold leader
  rw [ite_eq_right (by simp [hp]), ite_eq_left (by rfl), ite_eq_right (by simp [hp])]
  have : newDep Y = Y.dep := by unfold newDep; simp [hd]
  dsimp only
  rw [this]
  cases hmv : Y.mv <;> simp [hm, hc]

/-- Round 7: the claimer goes back with its leader. -/
theorem free_back {deg : ℕ} {rv : ℕ → ℕ} {o : Reg} {co : List Reg} {q : Option ℕ}
    (h1 : o.transit = false) (h2 : o.probe ≠ 2) (hw : ∀ b ∈ co, b.walk = false)
    (hl : ∀ b ∈ co, b.role = .lead → b.lab = o.lab →
      (b.cmd = .no ∨ (b.cmd = .take ∧ o.claim = 0)) ∧ b.probe = 0 ∧ b.claim = 2 ∧ b.mv = q)
    (he : ∃ b ∈ co, b.role = .lead ∧ b.lab = o.lab) :
    freeStep deg rv o co 7 = ({ o with claim := 0 }, q) := by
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
    obtain ⟨h6, h7, h8, h9⟩ := hl b h5 h4.1 h4.2
    dsimp only
    rw [ite_eq_right (by simp [hw b h5])]
    unfold follow
    rcases h6 with h6 | ⟨h6, h10⟩ <;> simp [*]

/-- **Round 7 for the robots that are not at `u`.** -/
theorem claim_others (hsn : SlotRun sn N T₀) (h : Claims (sn 0) N T₀ ld b u q) {X : Fin k → Prop} {L : Reg}
    (hX : ∀ i, AtU (sn 0) ld u i → X i)
    (hM : Mid (sn 0) (sn 7) ((sn 0).reg ld).lab X (sn 0).reg (sn 0).pos (T₀ + 7) 7)
    (hO : Only (sn 7) ((sn 0).reg ld).lab X ld u L) (hc : L.cmd = .no ∨ L.cmd = .take) :
    (∀ i, ¬ X i → (sn 0).role i = .stl → ((sn 0).reg i).lab = ((sn 0).reg ld).lab →
      (sn 8).reg i = { (sn 0).reg i with T := T₀ + 8 } ∧ (sn 8).pos i = (sn 0).pos i) ∧
    (∀ i, ¬ X i → Mate (sn 0) ld i → (sn 8).reg i = { (sn 0).reg i with T := T₀ + 8 } ∧ (sn 8).pos i = b) := by
  classical
  have h1 := hsn.lo
  have h2 := hsn.hi
  have h3 := hsn.div
  have hg := hsn.goods 7 (by omega)
  have hr' : (T₀ + 7) % 8 = 7 := by omega
  have hR := hsn.round 7 (by omega)
  have hG := hsn.graph 7 (by omega)
  refine ⟨fun i hi g1 g2 => ?_, fun i hi hm => ?_⟩
  · obtain ⟨g3, g4⟩ := obey_stl (B' := (sn 0).reg) hR hG hg (by omega) (by omega) hr' hM (h.cast hX) hO i hi g1 g2
      (obeyed_none _ hc _ _).symm
    rw [ite_eq_left rfl, endReg_plain (h.tree.home i g1).2.2] at g3
    refine ⟨g3, g4.trans ?_⟩
    unfold midPos
    split
    · rename_i h4
      obtain ⟨v, h6, h7⟩ := h.tree.paths i ⟨g1, fun _ => h4⟩
      exact tripPos_back (h.tree.home i g1).2.1 (tripPos_out (h.tree.home i g1).2.1 h6).2 h7
    · rfl
  · obtain ⟨g1, g2⟩ := (mate_def h.tree i).1 hm
    obtain ⟨g3, g4⟩ := hM.free i hi g1 g2
    have hp : (sn 0).pos i ≠ u := fun g => hi (hX i (Or.inr ⟨hm, g⟩))
    obtain ⟨g5, g6⟩ := h.mates i hm hp
    obtain ⟨co, hco, hreg, hpos⟩ := hR.step i
    have hc' := hco.good hg
    have hfr : ((sn 7).reg i).role = .free := by rw [g3]; exact g1
    unfold outOf at hreg hpos
    rw [core_free ((hg i).free hfr) hc' (by omega) (by omega), hr', g3] at hreg hpos
    rw [free_alone (o := { (sn 0).reg i with T := T₀ + 7 }) (h.tree.rest i (by rw [g1]; decide)).2.2.1 (h.away i hm)
      (fun b hb => (good_cmd (hc' b hb)).2) (fun c hcc g7 g8 => by
        obtain ⟨m, -, g9, rfl⟩ := hco.mem.1 hcc
        have := hO.one hM m g7 (g8.trans g2)
        rw [this, hO.pos, g4, g5] at g9
        exact h.ne g9.symm)] at hreg hpos
    exact ⟨hreg, hpos.trans (g4.trans g5)⟩

theorem goTo_back (h : Claims S N T ld b u q) : goTo S u (some q) = b := goTo_hop h.hop

/-- The register of the leader when it is back. -/
def backReg (L : Reg) (x T : ℕ) : Reg :=
  { L with ok := x, claim := 4, mv := none, cmd := .no, dmv := 0, got := false, T := T }

/-- **The leader loses the node and comes back**: nothing else in the tree has changed. -/
theorem lost_end (hsn : SlotRun sn N T₀) (h : Claims (sn 0) N T₀ ld b u q) (hL : Lost (sn 0) (sn 4) ld) :
    Still8 (sn 0) (sn 8) ((sn 0).reg ld).lab ld (T₀ + 8) ∧
      (sn 8).reg ld = backReg ((sn 0).reg ld) 0 (T₀ + 8) ∧ (sn 8).pos ld = b ∧
      ∀ i, Mate (sn 0) ld i → (sn 8).pos i = b ∧ ((sn 8).reg i).probe ≠ 2 ∧ ((sn 8).reg i).claim = 0 := by
  classical
  have h1 := hsn.lo
  have h2 := hsn.hi
  have h3 := hsn.div
  have hN := (h.tree.rest ld (by rw [h.tree.lead]; decide)).1
  have hcmd := (h.tree.rest ld (by rw [h.tree.lead]; decide)).2.2.2.2
  have htr := (h.tree.rest ld (by rw [h.tree.lead]; decide)).2.2.1
  have hgot := (h.tree.rest2 ld (by rw [h.tree.lead]; decide)).2
  have s4 := claim_four hsn h
  have ho : (if Held (sn 0) u then 3 else 0) = 3 ↔ Held (sn 0) u := by split <;> simp [*]
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = lostReg ((sn 0).reg ld) := ⟨_, rfl⟩
  have s5 : Cst (sn 0) (sn 5) ld u (T₀ + 5) 5 Z := by
    refine s4.step (r := 4) hsn h (by omega) h.tree.lead hcmd (by rw [hZ]; rfl) (by rw [hZ]; rfl) fun co hco deg rv => ?_
    rw [leader_claim3 (N := N) (T := T₀ + 4) (by exact hN) rfl (by omega) (by exact h.mode) (by omega)
      (by exact h.probe) (by exact h.claim), away_lost ((beaten_iff h ho s4 hco).2 hL), hZ]
    rfl
  have z1 : Z.role = .lead ∧ Z.cmd = .no ∧ Z.N = N ∧ Z.mode = .expand ∧ Z.probe = 0 ∧ Z.claim = 2 ∧ Z.dmv = 0 ∧
      Z.mv = some q := by
    rw [hZ]; exact ⟨h.tree.lead, hcmd, hN, h.mode, h.probe, rfl, h.dmv, h.retp⟩
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8⟩ := z1
  have st : ∀ r, 5 ≤ r → r < 7 → Cst (sn 0) (sn r) ld u (T₀ + r) r Z → Cst (sn 0) (sn (r + 1)) ld u (T₀ + (r + 1)) (r + 1) Z :=
    fun r g1 g2 g3 => g3.step hsn h g2 z1 z2 g3.lab rfl fun co _ deg rv =>
      leader_two (Y := { Z with T := T₀ + r }) (N := N) (T := T₀ + r) z3 rfl (by omega) z4 g2 g1 z5 z6
  have s7 := st 6 (by omega) (by omega) (st 5 (by omega) (by omega) s5)
  have hO := s7.only (T := T₀ + 7) h z1 z2
  obtain ⟨g1, g2⟩ := claim_others hsn h (fun _ => id) s7.mid hO (Or.inl z2)
  have hg := hsn.goods 7 (by omega)
  have hr' : (T₀ + 7) % 8 = 7 := by omega
  have hR := hsn.round 7 (by omega)
  have hG7 := hsn.graph 7 (by omega)
  have hrole7 : (sn 7).role ld = .lead := by unfold Snap.role; rw [s7.reg]; exact z1
  have hld : (sn 8).reg ld = backReg ((sn 0).reg ld) 0 (T₀ + 8) ∧ (sn 8).pos ld = b := by
    obtain ⟨co, hco, hreg, hpos⟩ := hR.step ld
    unfold outOf at hreg hpos
    rw [core_lead ((hg ld).lead hrole7) (by omega) (by omega), hr', s7.reg, s7.pos,
      leader_back (Y := { Z with T := T₀ + 7 }) z4 z5 z6 z7] at hreg hpos
    refine ⟨by rw [hreg, hZ]; rfl, ?_⟩
    rw [hpos, show ({ Z with T := T₀ + 7 } : Reg).mv = some q from z8, goTo_congr hG7]
    exact goTo_back h
  have hcl : ∀ i, Mate (sn 0) ld i → (sn 0).pos i = u →
      (sn 8).reg i = { (sn 0).reg i with claim := 0, T := T₀ + 8 } ∧ (sn 8).pos i = b := by
    intro i hi hp
    obtain ⟨g3, g4⟩ := s7.mate i hi hp
    obtain ⟨g5, g6⟩ := (mate_def h.tree i).1 hi
    obtain ⟨co, hco, hreg, hpos⟩ := hR.step i
    have hc := hco.good hg
    have hfr : ((sn 7).reg i).role = .free := by rw [g3]; exact g5
    unfold outOf at hreg hpos
    rw [core_free ((hg i).free hfr) hc (by omega) (by omega), hr', g3, g4] at hreg hpos
    rw [free_back (o := { (sn 0).reg i with T := T₀ + 7 }) (q := some q) (h.tree.rest i (by rw [g5]; decide)).2.2.1
      (h.away i hi) (fun b hb => (good_cmd (hc b hb)).2) (fun c hc' g7 g8 => by
        obtain ⟨m, -, -, rfl⟩ := hco.mem.1 hc'
        have := hO.one s7.mid m g7 (g8.trans g6)
        rw [this, s7.reg]; exact ⟨Or.inl z2, z5, z6, z8⟩)
      ⟨_, hco.mem.2 ⟨ld, (h.mate_ne hi).symm, s7.pos.trans g4.symm, rfl⟩, hrole7, by rw [s7.reg]; exact s7.lab.trans g6.symm⟩]
      at hreg hpos
    exact ⟨hreg, by rw [hpos, goTo_congr hG7]; exact goTo_back h⟩
  have hmate : ∀ i, Mate (sn 0) ld i → (sn 8).pos i = b ∧ ((sn 8).reg i).probe ≠ 2 ∧ ((sn 8).reg i).claim = 0 ∧
      (sn 8).role i = .free ∧ Quiet ((sn 8).reg i) := by
    intro i hi
    have g5 := ((mate_def h.tree i).1 hi).1
    have q3 := h.tree.rest i (by rw [g5]; decide)
    have q4 := h.tree.rest2 i (by rw [g5]; decide)
    unfold Snap.role
    by_cases hp : (sn 0).pos i = u
    · obtain ⟨g3, g4⟩ := hcl i hi hp
      rw [g3]; exact ⟨g4, h.away i hi, rfl, g5, q3.2.2.1, q4.1, q3.2.2.2.2, q4.2⟩
    · have hnX : ¬ AtU (sn 0) ld u i := by
        rintro (g | g)
        · exact h.mate_ne hi g
        · exact hp g.2
      obtain ⟨g3, g4⟩ := g2 i hnX hi
      rw [g3]; exact ⟨g4, h.away i hi, (h.mates i hi hp).2, g5, q3.2.2.1, q4.1, q3.2.2.2.2, q4.2⟩
  have hnS : ∀ i, (sn 0).role i = .stl → ¬ AtU (sn 0) ld u i := by
    rintro i g (e | e)
    · rw [e, h.tree.lead] at g; cases g
    · rw [((mate_def h.tree i).1 e.1).1] at g; cases g
  refine ⟨⟨fun i q1 q2 => g1 i (hnS i q1) q1 q2, fun i q1 q2 => ?_, ?_, fun i q1 q2 q3 => ?_,
    fun i => (slot_hist hsn 8 le_rfl i).2.2.1⟩, hld.1, hld.2, fun i hi => ?_⟩
  · obtain ⟨-, -, -, q3⟩ := hmate i ((mate_def h.tree i).2 ⟨q1, q2⟩); exact q3
  · unfold Snap.role; rw [hld.1]; exact ⟨h.tree.lead, htr, rfl, rfl, rfl⟩
  · have hnX : ¬ AtU (sn 0) ld u i := by
      rintro (e | e)
      · rw [e, h.tree.lead] at q1; cases q1
      · rw [((mate_def h.tree i).1 e.1).1] at q1; cases q1
    obtain ⟨-, g5⟩ := obey_back hR hg (by omega) (by omega) s7.mid hO i hnX q2 q3
    unfold Snap.role at q1
    rw [q1] at g5; rcases g5 with g5 | g5 <;> cases g5
  · obtain ⟨q1, q2, q3, -⟩ := hmate i hi; exact ⟨q1, q2, q3⟩
end

section
/-! ## Only a leader that wins its claim gives the command `take` -/

variable {deg : ℕ} {rv : ℕ → ℕ} {a b : Reg} {co : List Reg} {r : ℕ}

/-- The register does not hold the command `take`. -/
def NoTake (a : Reg) : Prop := a.cmd ≠ .take

theorem noTake_tour (h : NoTake a) {R : NodeRec} (hb : tourStep a R = some b) : NoTake b := by
  unfold tourStep at hb
  split at hb
  · cases hb; exact h
  · split at hb
    · cases hb
    · cases hb; exact h

theorem noTake_event (h : NoTake a) (e : Ev) : NoTake (event a e) := by
  unfold event; split <;> exact h

theorem noTake_cover (h : NoTake a) : NoTake (coverStep a co r) := by
  by_cases hw : a.wait = true
  · by_cases hg : r = 4 ∧ a.got = false
    · obtain ⟨rfl, hg⟩ := hg
      rw [SyncLinearCover.cover_leave hw hg]; unfold SyncLinearCover.leaveRes
      dsimp only
      by_cases c1 : a.lk = 1
      · simp only [c1]; exact h
      · by_cases c2 : a.lk = 2
        · simp only [c2]; exact h
        · rw [ite_eq_right c1, ite_eq_right c2]; exact h
    · rw [SyncLinearCover.cover_wait hw (by by_cases h4 : r = 4 <;> simp_all)]; exact h
  · have hw : a.wait = false := by simpa using hw
    cases hrd : rd a co r with
    | none => rw [SyncLinearCover.cover_quiet hw hrd]; exact h
    | some c =>
      by_cases hne : SyncLinearCover.coEmit a (recHere c) = true ∧ a.pend = true
      · rw [SyncLinearCover.cover_pair hw hrd hne.1 hne.2]; unfold SyncLinearCover.pairRes
        cases nextQ a (recHere c) with
        | some p => exact (by decide : Cmd.pair ≠ Cmd.take)
        | none =>
          dsimp only
          split <;> exact (by decide : Cmd.pair ≠ Cmd.take)
      · rw [SyncLinearCover.cover_go hw hrd hne]; unfold SyncLinearCover.goRes
        dsimp only
        split
        · rename_i hb
          refine noTake_tour ?_ hb
          split <;> exact h
        · change (if _ then _ else _ : Reg).cmd ≠ _
          split <;> exact h

theorem noTake_uncover (h : NoTake a) : NoTake (uncoverStep a co r) := by
  unfold uncoverStep
  dsimp only
  split
  · exact h
  · split
    · exact (by decide : Cmd.unpair ≠ Cmd.take)
    · split
      · rename_i g; refine noTake_tour ?_ g; split
        · exact (by decide : Cmd.unpair ≠ Cmd.take)
        · exact h
      · repeat' split
        all_goals first | exact h | exact (by decide : Cmd.unpair ≠ Cmd.take)

theorem noTake_ret (h : NoTake a) : NoTake (retStep a co r) := by
  unfold retStep
  split
  · exact noTake_uncover h
  · split <;> exact h

theorem noTake_expand (h : NoTake a) : NoTake (expandStep deg rv a co r) := by
  rw [expandStep_eq]
  have key : ∀ A, NoTake A → NoTake (expTail A co r) := by
    intro A h
    unfold expTail
    repeat' split
    all_goals first
      | exact h
      | (refine noTake_event ?_ _; exact h)
      | (unfold tourRes; repeat' split
         all_goals exact h)
  split
  · exact h
  · split
    · refine key _ ?_
      unfold expandDecide
      dsimp only
      repeat' split
      all_goals first
        | exact h
        | exact (by decide : Cmd.door ≠ Cmd.take)
        | exact (by decide : Cmd.setf ≠ Cmd.take)
    · exact key _ h

theorem noTake_back (h : NoTake a) : NoTake (claimBack a) := by
  unfold claimBack
  dsimp only
  repeat' split
  all_goals first
    | (refine noTake_event ?_ _; exact (by decide : Cmd.door ≠ Cmd.take))
    | (refine noTake_event ?_ _; exact h)
    | exact h

/-- The command `take` comes from a claim that is won in round 4. -/
theorem leader_take {l N T : ℕ} (h0 : LL0 l N T a) (hT : T < L0 N) (h : NoTake a) (hr : r < 7) :
    NoTake (leader deg rv a co r).1 ∨ (r = 4 ∧ a.claim = 3 ∧ ¬ Beaten a co) := by
  have hs := leadStart_ll h0 hT
  have h1 : NoTake (leadStart a) := by
    unfold leadStart
    repeat' split
    all_goals exact h
  have h2 : (leadStart a).claim = a.claim ∧ (leadStart a).ok = a.ok ∧ (leadStart a).lab = a.lab := by
    unfold leadStart
    repeat' split
    all_goals exact ⟨rfl, rfl, rfl⟩
  unfold leader
  split
  · left
    unfold prober
    repeat' split
    all_goals exact h
  · rw [ite_eq_right (by simp; omega)]
    dsimp only
    have hB : Beaten (leadStart a) co ↔ Beaten a co := by unfold Beaten; rw [h2.2.1, h2.2.2]
    rw [← h2.1, ← hB]
    generalize leadStart a = c at hs h1
    by_cases c3 : c.claim = 3
    · rw [ite_eq_left (by simp [c3])]
      by_cases r4 : r = 4
      · subst r4
        by_cases g : Beaten c co
        · left; rw [away_lost g]; exact h1
        · exact Or.inr ⟨rfl, c3, g⟩
      · left; rw [away_other r4]; exact h1
    · left
      rw [ite_eq_right (by simp [c3])]
      repeat' split
      · exact h1
      · exact noTake_back h1
      · exact noTake_cover h1
      · exact noTake_expand h1
      · exact noTake_ret h1
      · exact noTake_uncover h1
      · rw [linkStep_idle hs.2.2.2.2.2.2.2.2] <;> assumption
end

section
variable {sn : ℕ → Snap n D k} {N T₀ j r : ℕ} {ld : Fin k} {b u : Fin n} {q : ℕ} {S : Snap n D k}

/-- What holds in every tree before a slot. -/
structure Calm0 (S : Snap n D k) : Prop where
  cmd : ∀ i, S.role i = .lead → (S.reg i).cmd = .no
  got : ∀ i, S.role i = .lead → (S.reg i).got = false
  step : StepOk S

theorem take_four (hsn : SlotRun sn N T₀) (h : Calm0 (sn 0)) :
    ∀ r ≤ 4, (∀ i, (sn r).role i = .lead → ((sn r).reg i).cmd ≠ .take) ∧
      ∀ i, (sn 0).role i = .neu → (sn r).reg i = (sn 0).reg i ∧ (sn r).pos i = (sn 0).pos i := by
  intro r
  induction r with
  | zero => exact fun _ => ⟨fun i hi => by rw [h.cmd i hi]; decide, fun i _ => ⟨rfl, rfl⟩⟩
  | succ r ih =>
    intro hr
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have h1 := hsn.lo
    have h2 := hsn.hi
    have h3 := hsn.div
    have hg := hsn.goods r (by omega)
    have hR := hsn.round r (by omega)
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have hl : (sn r).role i = .lead := (round_good hR hg (by omega) (by omega) i).2.2.1 hi
      obtain ⟨co, -, hreg, -⟩ := hR.step i
      unfold outOf at hreg
      rw [core_lead ((hg i).lead hl) (by omega) (by omega), show (T₀ + r) % 8 = r by omega] at hreg
      rw [hreg]
      exact (leader_take ((hg i).lead hl) (by omega) (ih1 i hl) (by omega)).resolve_right fun g => by omega
    · obtain ⟨g1, g2⟩ := ih2 i hi
      have hn : (sn r).role i = .neu := by unfold Snap.role; rw [g1]; exact hi
      rcases (round_good hR hg (by omega) (by omega) i).2.2.2.2 hn with ⟨g3, g4⟩ | ⟨m, g3, g4, -⟩
      · exact ⟨g3.trans g1, g4.trans g2⟩
      · exact absurd g4 (ih1 m g3)

/-- **The command `take` in round 5** is given only by the leader that has won its claim. -/
theorem take_five (hsn : SlotRun sn N T₀) (h0 : Calm0 (sn 0)) {i : Fin k} (hi : (sn 5).role i = .lead)
    (hc : ((sn 5).reg i).cmd = .take) : (sn 4).role i = .lead ∧ ((sn 4).reg i).claim = 3 ∧
      (sn 5).pos i = (sn 4).pos i ∧ ((sn 5).reg i).lab = ((sn 4).reg i).lab ∧
      ∀ m, m ≠ i → (sn 4).role m = .lead → (sn 4).pos m = (sn 4).pos i → ((sn 4).reg m).claim = 3 →
        ((sn 4).reg i).lab ≤ ((sn 4).reg m).lab := by
  have h1 := hsn.lo
  have h2 := hsn.hi
  have h3 := hsn.div
  have hg := hsn.goods 4 (by omega)
  have hR := hsn.round 4 (by omega)
  have hl : (sn 4).role i = .lead := (round_good hR hg (by omega) (by omega) i).2.2.1 hi
  have hlab := ((round_good hR hg (by omega) (by omega) i).2.2.2.1 (by rw [hl]; decide)).2
  obtain ⟨co, hco, hreg, hpos⟩ := hR.step i
  unfold outOf at hreg hpos
  rw [core_lead ((hg i).lead hl) (by omega) (by omega), show (T₀ + 4) % 8 = 4 by omega] at hreg hpos
  rcases leader_take (deg := (sn 4).G.degree ((sn 4).pos i)) (rv := revN ((sn 4).G.rev ((sn 4).pos i))) (co := co)
    ((hg i).lead hl) (by omega) ((take_four hsn h0 4 le_rfl).1 i hl) (r := 4) (by omega) with g | ⟨-, g1, g2⟩
  · exact absurd (by rw [hreg] at hc; exact hc) g
  · refine ⟨hl, g1, ?_, hlab, fun m hm q1 q2 q3 => ?_⟩
    · rw [hpos]; dsimp only; rw [leader_stay (by omega)]; rfl
    · by_contra q4
      exact g2 (Or.inr (Or.inr ⟨_, hco.mem.2 ⟨m, hm, q2, rfl⟩, q1, q3, by omega⟩))
end

section
/-! ## The claim slot: the node is won, and somebody else settles -/

variable {sn : ℕ → Snap n D k} {N T₀ j r : ℕ} {ld : Fin k} {b u : Fin n} {q : ℕ} {Y Y' : Reg}
  {S S₀ S' : Snap n D k} {T l : ℕ}

theorem mid_mono {X X' : Fin k → Prop} {B : Fin k → Reg} {P : Fin k → Fin n} (h : Mid S₀ S l X B P T r)
    (hX : ∀ i, X i → X' i) : Mid S₀ S l X' B P T r :=
  ⟨fun i g => h.stl i fun e => g (hX i e), fun i g => h.free i fun e => g (hX i e),
    fun i g => h.back i fun e => g (hX i e)⟩

/-- Round 5 for the unsettled robot at the new node: it settles, unless a neutral robot does. -/
theorem free_take {deg : ℕ} {rv : ℕ → ℕ} {o L : Reg} {co : List Reg} (h1 : o.transit = false)
    (h2 : o.probe ≠ 2) (hw : ∀ b ∈ co, b.walk = false) (hl : ∀ c ∈ co, c.role = .lead → c.lab = o.lab → c = L)
    (hL : L ∈ co) (hr : L.role = .lead) (hb : L.lab = o.lab) (hc : L.cmd = .take) (ho : o.claim ≠ 0) :
    freeStep deg rv o co 5 = ((if co.any (fun c => c.role == .neu) then { o with claim := 0 } else
      becomeSet o {} L.a1 L.a2), none) := by
  unfold freeStep
  rw [ite_eq_right (by simp [h1]), ite_eq_right (by simp [h2])]
  rw [show (if ((5 : ℕ) == 1) = true then co.find? fun b => b.walk && b.mode == .t2end && b.fini
      else none) = none from rfl]
  dsimp only
  cases hf : co.find? fun b => (b.role == .lead && b.lab == o.lab) || (b.walk && b.carry) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp [hr, hb]) (hf L hL)
  | some c =>
    have h4 := List.find?_some hf
    have h5 := List.mem_of_find?_eq_some hf
    simp only [hw c h5, Bool.false_and, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at h4
    obtain rfl := hl c h5 h4.1 h4.2
    dsimp only
    rw [ite_eq_right (by simp [hw c h5])]
    unfold follow
    by_cases g : co.any (fun c => c.role == .neu) = true
    · simp [hc, ho, g]
    · simp [hc, ho, g]

/-- A robot that has just settled stays as it is. -/
theorem stl_round {y : Fin k} {R : NodeRec} (hR : Round S S') (hg : ∀ i, Good N T (S.reg i)) (h1 : G0 N ≤ T)
    (h2 : T + 1 < L0 N) {i₀ : ℕ} (hy : S.reg y = stlReg i₀ l N T R)
    (hq : ∀ i, S.role i ≠ .neu → (S.reg i).lab = l → ((S.reg i).cmd = .no ∨ (S.reg i).cmd = .take) ∧
      (S.role i = .stl → (S.reg i).trip ≠ 1)) :
    S'.reg y = stlReg i₀ l N (T + 1) R ∧ S'.pos y = S.pos y := by
  obtain ⟨co, hco, hreg, hpos⟩ := hR.step y
  have hc := hco.good hg
  have hs : (S.reg y).role = .stl := by rw [hy]; rfl
  unfold outOf at hreg hpos
  rw [core_stl ((hg y).stl hs) hc h1 h2, hy] at hreg hpos
  rw [settler_one (a := stlReg i₀ l N T R) (T := T) (N := N) rfl rfl (by omega) rfl rfl rfl (by
    intro c hc'
    obtain ⟨m, -, -, rfl⟩ := hco.mem.1 hc'
    refine ⟨(good_cmd (hg m)).2, fun g1 g2 => ?_, fun g1 g2 => ?_⟩
    · rcases (hq m (by unfold Snap.role; rcases g2 with g2 | g2 <;> rw [g2] <;> decide) g1).1 with g | g
      · exact Or.inl g
      · exact Or.inr (Or.inl g)
    · exact (hq m (by unfold Snap.role; rw [g2]; decide) g1).2 g2)] at hreg hpos
  exact ⟨hreg, hpos⟩

/-- The robots at `u` of the tree or neutral, at the beginning of the slot. -/
def Near (S : Snap n D k) (ld : Fin k) (u : Fin n) (i : Fin k) : Prop :=
  AtU S ld u i ∨ (S.role i = .neu ∧ S.pos i = u)

/-- The tree before the rounds 6 and 7 of a won claim: `y` has settled with the record `R`. -/
structure WonSt (S S' : Snap n D k) (N : ℕ) (ld : Fin k) (u : Fin n) (T r : ℕ) (Y : Reg) (y : Fin k)
    (R : NodeRec) : Prop where
  mid : Mid S S' (S.reg ld).lab (Near S ld u) S.reg S.pos T r
  reg : S'.reg ld = { Y with T := T }
  pos : S'.pos ld = u
  new : S'.reg y = stlReg (S.reg y).id (S.reg ld).lab N T R
  npos : S'.pos y = u
  mate : ∀ i, Mate S ld i → S.pos i = u → i ≠ y → S'.reg i = { S.reg i with claim := 0, T := T } ∧ S'.pos i = u
  neu : ∀ i, S'.role i = .neu → S'.pos i ≠ u
  one : ∀ i, S.role i = .neu → S.pos i = u → i = y

theorem WonSt.only (h : Claims S N T₀ ld b u q) {y : Fin k} {R : NodeRec}
    (hW : WonSt S S' N ld u T r Y y R) (hrole : Y.role = .lead) (hlab : Y.lab = (S.reg ld).lab) (hcmd : Y.cmd = .take) :
    Only S' (S.reg ld).lab (Near S ld u) ld u { Y with T := T } := by
  refine ⟨Or.inl (Or.inl rfl), hW.reg, hW.pos, hrole, hlab, Or.inr (Or.inl hcmd), fun i hi hne _ _ => ?_,
    fun _ i g1 g2 => absurd g2 (hW.neu i g1)⟩
  by_cases e : i = y
  · unfold Snap.role; rw [e, hW.new]; exact ⟨rfl, by simp [stlReg], fun _ => by simp [stlReg]⟩
  · rcases hi with (hi | ⟨g1, g2⟩) | ⟨g1, g2⟩
    · exact absurd hi hne
    · have g4 := ((mate_def h.tree i).1 g1).1
      unfold Snap.role
      rw [(hW.mate i g1 g2 e).1]
      exact ⟨(h.tree.rest i (by rw [g4]; decide)).2.2.2.2, fun g => absurd (g4.symm.trans g) (by decide),
        fun g => absurd (g4.symm.trans g) (by decide)⟩
    · exact absurd (hW.one i g1 g2) e

theorem Claims.near (h : Claims S N T ld b u q) : Cast N (S.reg ld).lab (Near S ld u) S.reg :=
  h.cast fun _ => Or.inl

/-- The commands and trips in the tree, for `stl_round`. -/
theorem quiet_of {X : Fin k → Prop} {L : Reg} (hO : Only S l X ld u L) (hM : Mid S₀ S l X S₀.reg S₀.pos T r)
    (hC : Cast N l X S₀.reg) (hc : L.cmd = .no ∨ L.cmd = .take) (hfr : ∀ i, S₀.role i = .free → (S₀.reg i).cmd = .no)
    (i : Fin k) (h1 : S.role i ≠ .neu) (h2 : (S.reg i).lab = l) :
    ((S.reg i).cmd = .no ∨ (S.reg i).cmd = .take) ∧ (S.role i = .stl → (S.reg i).trip ≠ 1) := by
  by_cases e : i = ld
  · rw [e]; unfold Snap.role; rw [hO.reg]
    exact ⟨hc, fun g => absurd (hO.role.symm.trans g) (by decide)⟩
  · by_cases hX : X i
    · obtain ⟨g1, -, g3⟩ := hO.others i hX e h1 h2; exact ⟨Or.inl g1, g3⟩
    · obtain ⟨g1, g2⟩ := hM.back i hX h1 h2
      rcases g2 with g2 | g2
      · rw [(hM.stl i hX g2 g1).1]
        exact ⟨Or.inl (hC.stl i hX g2 g1).cmd, fun _ => (hC.stl i hX g2 g1).trip_ne⟩
      · unfold Snap.role
        rw [(hM.free i hX g2 g1).1]
        exact ⟨Or.inl (hfr i g2), fun g => absurd (g2.symm.trans g) (by decide)⟩

/-- Who gives the command `take` at `u` in round 5. -/
theorem take_only (hsn : SlotRun sn N T₀) (h0 : Calm0 (sn 0)) (h : Claims (sn 0) N T₀ ld b u q)
    (h4 : (sn 4).pos ld = u) (h5 : (sn 5).role ld = .lead) (hc : ((sn 5).reg ld).cmd = .take)
    (m : Fin k) (hm : (sn 5).role m = .lead) (hmc : ((sn 5).reg m).cmd = .take) (hp : (sn 5).pos m = u) : m = ld := by
  by_contra e
  obtain ⟨a1, a2, a3, a4, a5⟩ := take_five hsn h0 h5 hc
  obtain ⟨b1, b2, b3, b4, b5⟩ := take_five hsn h0 hm hmc
  have hpm : (sn 4).pos m = u := b3.symm.trans hp
  have g1 := a5 m e b1 (hpm.trans h4.symm) b2
  have g2 := b5 ld (Ne.symm e) a1 (h4.trans hpm.symm) a2
  have c1 := slot_hist hsn 4 (by omega) m
  have c2 := slot_hist hsn 4 (by omega) ld
  have c3 := c1.2.1 b1
  refine e (h.tree.only m c3 ?_)
  rw [← (c1.2.2.1 (by rw [c3]; decide)).2, ← (c2.2.2.1 (by rw [h.tree.lead]; decide)).2]
  exact le_antisymm g2 g1

theorem neu_five (hsn : SlotRun sn N T₀) (h0 : Calm0 (sn 0)) (i : Fin k) (hi : (sn 0).role i = .neu) :
    (sn 5).reg i = (sn 0).reg i ∧ (sn 5).pos i = (sn 0).pos i := by
  have h1 := hsn.lo
  have h2 := hsn.hi
  obtain ⟨g0, g⟩ := take_four hsn h0 4 le_rfl
  obtain ⟨g1, g2⟩ := g i hi
  have hn : (sn 4).role i = .neu := by unfold Snap.role; rw [g1]; exact hi
  rcases (round_good (hsn.round 4 (by omega)) (hsn.goods 4 (by omega)) (by omega) (by omega) i).2.2.2.2 hn with
    ⟨g3, g4⟩ | ⟨m, g3, g4, -⟩
  · exact ⟨g3.trans g1, g4.trans g2⟩
  · exact absurd g4 (g0 m g3)

/-- **Round 5 of a won claim.** -/
theorem won_five (hsn : SlotRun sn N T₀) (h0 : Calm0 (sn 0)) (h : Claims (sn 0) N T₀ ld b u q)
    (hN : ∀ i i', (sn 0).role i = .neu → (sn 0).role i' = .neu → (sn 0).pos i = (sn 0).pos i' → i = i')
    (h4 : (sn 4).pos ld = u) (h5 : Cst (sn 0) (sn 5) ld u (T₀ + 5) 5 Y)
    (y1 : Y.role = .lead) (y2 : Y.cmd = .take) (y3 : Y.N = N) (y4 : Y.mode = .expand) (y5 : Y.probe = 0)
    (y6 : Y.claim = 2) {y : Fin k} (hy : ((sn 0).role y = .neu ∧ (sn 0).pos y = u) ∨
      ((∀ i, (sn 0).role i = .neu → (sn 0).pos i ≠ u) ∧ Mate (sn 0) ld y ∧ (sn 0).pos y = u)) :
    WonSt (sn 0) (sn 6) N ld u (T₀ + 6) 6 Y y { par := Y.a1, sib := Y.a2 } := by
  classical
  have h1 := hsn.lo
  have h2 := hsn.hi
  have h3 := hsn.div
  have hg := hsn.goods 5 (by omega)
  have hr' : (T₀ + 5) % 8 = 5 := by omega
  have hR := hsn.round 5 (by omega)
  have hl5 : (sn 5).role ld = .lead := by unfold Snap.role; rw [h5.reg]; exact y1
  have hc5 : ((sn 5).reg ld).cmd = .take := by rw [h5.reg]; exact y2
  have hM := mid_mono h5.mid (X' := Near (sn 0) ld u) fun _ => Or.inl
  have hneu : ∀ i, (sn 5).role i = .neu → (sn 0).role i = .neu ∧ (sn 5).pos i = (sn 0).pos i := by
    intro i hi
    by_cases g : (sn 0).role i = .neu
    · exact ⟨g, (neu_five hsn h0 i g).2⟩
    · exact absurd hi ((slot_hist hsn 5 (by omega) i).2.2.1 g).1
  have hO : Only (sn 5) ((sn 0).reg ld).lab (Near (sn 0) ld u) ld u { Y with T := T₀ + 5 } := by
    refine ⟨Or.inl (Or.inl rfl), h5.reg, h5.pos, y1, h5.lab, Or.inr (Or.inl y2), fun i hi hne g1 _ => ?_,
      fun _ i g1 g2 => ?_⟩
    · rcases hi with (hi | ⟨g3, g4⟩) | ⟨g3, g4⟩
      · exact absurd hi hne
      · have g5 := ((mate_def h.tree i).1 g3).1
        unfold Snap.role
        rw [(h5.mate i g3 g4).1]
        exact ⟨(h.tree.rest i (by rw [g5]; decide)).2.2.2.2, fun g => absurd (g5.symm.trans g) (by decide),
          fun g => absurd (g5.symm.trans g) (by decide)⟩
      · exact absurd (by unfold Snap.role; rw [(neu_five hsn h0 i g3).1]; exact g3) g1
    · obtain ⟨g3, g4⟩ := hneu i g1
      exact Or.inr ⟨g3, g4.symm.trans g2⟩
  have hm6 := (obey_mid (T := T₀ + 5) (B' := (sn 0).reg) hR (hsn.graph 5 (by omega)) hg (by omega) (by omega) hr'
    (by omega) hM h.near hO (fun i _ _ _ => (obeyed_none _ (Or.inr y2) _ _).symm) fun i _ => rfl).1
  -- the neutral robot at `u`
  have hnew : ∀ i, (sn 0).role i = .neu → (sn 0).pos i = u →
      (sn 6).reg i = stlReg ((sn 0).reg i).id ((sn 0).reg ld).lab N (T₀ + 6) { par := Y.a1, sib := Y.a2 } ∧
        (sn 6).pos i = u := by
    intro i g1 g2
    obtain ⟨g3, g4⟩ := neu_five hsn h0 i g1
    have hn : (sn 5).role i = .neu := by unfold Snap.role; rw [g3]; exact g1
    have hne : i ≠ ld := by intro e; rw [e, h.tree.lead] at g1; cases g1
    rcases (round_good hR hg (by omega) (by omega) i).2.2.2.2 hn with ⟨g5, -⟩ | ⟨m, g5, g6, g7, g8, g9⟩
    · exfalso
      obtain ⟨co, hco, hreg, -⟩ := hR.step i
      have hneq : ((sn 5).reg i).role = .neu := hn
      have hx := (hg i).neu hneq
      unfold outOf at hreg
      rw [show core ((sn 5).G.degree ((sn 5).pos i)) (revN ((sn 5).G.rev ((sn 5).pos i))) ((sn 5).reg i) co =
        (neutralStep ((sn 5).reg i) co, none) by rw [hx]; rfl] at hreg
      unfold neutralStep at hreg
      cases hf : co.find? fun b => b.role == .lead && b.cmd == .take with
      | none =>
        rw [List.find?_eq_none] at hf
        refine hf _ (hco.mem.2 ⟨ld, hne.symm, h5.pos.trans (g4.trans g2).symm, rfl⟩) ?_
        have e1 : ((sn 5).reg ld).role = .lead := hl5
        simp [e1, hc5]
      | some c =>
        rw [hf] at hreg
        have c1 := List.find?_some hf
        obtain ⟨m, -, c2, rfl⟩ := hco.mem.1 (List.mem_of_find?_eq_some hf)
        simp only [Bool.and_eq_true, beq_iff_eq] at c1
        have em : m = ld := take_only hsn h0 h h4 hl5 hc5 m c1.1 c1.2 (c2.trans (g4.trans g2))
        have : ((sn 6).reg i).role = .stl := by
          rw [hreg]
          dsimp only
          rw [show ∀ (a : Reg) (z : ℕ), ({ a with id := z } : Reg).role = a.role from fun _ _ => rfl]
          have : ((sn 5).reg m).N = N ∧ ((sn 5).reg m).T = T₀ + 5 := by
            rw [em, h5.reg]; exact ⟨y3, rfl⟩
          rw [tick_eq] <;> simp [becomeSet, stlReg, this] <;> omega
        rw [g5, hneq] at this; cases this
    · have : m = ld := take_only hsn h0 h h4 hl5 hc5 m g5 g6 (g7.trans (g4.trans g2))
      rw [this, h5.reg, g3] at g9
      rw [show ({ Y with T := T₀ + 5 } : Reg).lab = ((sn 0).reg ld).lab from h5.lab] at g9
      exact ⟨g9, g8.trans (g4.trans g2)⟩
  -- the unsettled robot at `u`
  have hmate : ∀ i, Mate (sn 0) ld i → (sn 0).pos i = u →
      (sn 6).reg i = (if ∃ m, (sn 0).role m = .neu ∧ (sn 0).pos m = u then { (sn 0).reg i with claim := 0, T := T₀ + 6 }
        else stlReg ((sn 0).reg i).id ((sn 0).reg ld).lab N (T₀ + 6) { par := Y.a1, sib := Y.a2 }) ∧
        (sn 6).pos i = u := by
    intro i g1 g2
    obtain ⟨g3, g4⟩ := h5.mate i g1 g2
    obtain ⟨g5, g6⟩ := (mate_def h.tree i).1 g1
    have hrest := h.tree.rest i (by rw [g5]; decide)
    obtain ⟨co, hco, hreg, hpos⟩ := hR.step i
    have hc := hco.good hg
    have hfr : ((sn 5).reg i).role = .free := by rw [g3]; exact g5
    unfold outOf at hreg hpos
    rw [core_free ((hg i).free hfr) hc (by omega) (by omega), hr', g3] at hreg hpos
    rw [free_take (o := { (sn 0).reg i with T := T₀ + 5 }) (L := { Y with T := T₀ + 5 }) hrest.2.2.1 (h.away i g1)
      (fun b hb => (good_cmd (hc b hb)).2) (fun c hc' g7 g8 => by
        obtain ⟨m, -, -, rfl⟩ := hco.mem.1 hc'
        rw [hO.one hM m g7 (g8.trans g6)]; exact h5.reg)
      (hco.mem.2 ⟨ld, (h.mate_ne g1).symm, h5.pos.trans g4.symm, h5.reg⟩) y1 (h5.lab.trans g6.symm) y2
      (h.takes i g1 g2)] at hreg hpos
    have key : co.any (fun c => c.role == .neu) = true ↔ ∃ m, (sn 0).role m = .neu ∧ (sn 0).pos m = u := by
      rw [List.any_eq_true]
      constructor
      · rintro ⟨c, c1, c2⟩
        obtain ⟨m, -, c3, rfl⟩ := hco.mem.1 c1
        obtain ⟨c4, c5⟩ := hneu m (beq_iff_eq.1 c2)
        exact ⟨m, c4, c5.symm.trans (c3.trans g4)⟩
      · rintro ⟨m, c1, c2⟩
        obtain ⟨c3, c4⟩ := neu_five hsn h0 m c1
        refine ⟨_, hco.mem.2 ⟨m, fun e => ?_, c4.trans (c2.trans g4.symm), rfl⟩, ?_⟩
        · rw [e, g5] at c1; cases c1
        · rw [c3]; have : ((sn 0).reg m).role = .neu := c1; simp [this]
    refine ⟨?_, hpos.trans g4⟩
    rw [hreg]
    by_cases g : ∃ m, (sn 0).role m = .neu ∧ (sn 0).pos m = u
    · rw [ite_eq_left g, ite_eq_left (key.2 g)]
    · rw [ite_eq_right g, ite_eq_right (fun e => g (key.1 e))]
      unfold becomeSet stlReg
      simp only [g6, hrest.1]
  refine ⟨hm6, ?_, ?_, ?_, ?_, fun i g1 g2 g3 => ?_, fun i g1 g2 => ?_, fun i g1 g2 => ?_⟩
  · obtain ⟨co, hco, hreg, -⟩ := hR.step ld
    unfold outOf at hreg
    rw [core_lead ((hg ld).lead hl5) (by omega) (by omega), hr', h5.reg,
      leader_two (Y := { Y with T := T₀ + 5 }) (N := N) (T := T₀ + 5) y3 rfl (by omega) y4 (by omega) (by omega) y5 y6] at hreg
    rw [hreg]
  · obtain ⟨co, hco, -, hpos⟩ := hR.step ld
    unfold outOf at hpos
    rw [core_lead ((hg ld).lead hl5) (by omega) (by omega), hr', h5.reg,
      leader_two (Y := { Y with T := T₀ + 5 }) (N := N) (T := T₀ + 5) y3 rfl (by omega) y4 (by omega) (by omega) y5 y6] at hpos
    exact hpos.trans h5.pos
  · rcases hy with ⟨g1, g2⟩ | ⟨g1, g2, g3⟩
    · exact (hnew y g1 g2).1
    · rw [(hmate y g2 g3).1, ite_eq_right]
      rintro ⟨m, c1, c2⟩; exact g1 m c1 c2
  · rcases hy with ⟨g1, g2⟩ | ⟨g1, g2, g3⟩
    · exact (hnew y g1 g2).2
    · exact (hmate y g2 g3).2
  · rcases hy with ⟨c1, c2⟩ | ⟨c1, c2, c3⟩
    · obtain ⟨e1, e2⟩ := hmate i g1 g2
      rw [ite_eq_left ⟨y, c1, c2⟩] at e1; exact ⟨e1, e2⟩
    · exact absurd (h.one i y g1 c2 g2 c3) g3
  · by_cases c : (sn 0).role i = .neu
    · rcases (slot_hist hsn 6 (by omega) i).2.2.2 c with ⟨c1, c2⟩ | ⟨c1, -⟩
      · have := (hnew i c (c2.symm.trans g2)).1
        have c3 : ((sn 6).reg i).role = .neu := g1
        rw [this] at c3; cases c3
      · exact c1 g1
    · exact absurd g1 ((slot_hist hsn 6 (by omega) i).2.2.1 c).1
  · rcases hy with ⟨c1, c2⟩ | ⟨c1, -⟩
    · exact hN i y g1 c1 (g2.trans c2.symm)
    · exact absurd g2 (c1 i g1)
end

section
variable {sn : ℕ → Snap n D k} {N T₀ j r : ℕ} {ld : Fin k} {b u : Fin n} {q : ℕ} {Y Y' : Reg}
  {S S₀ S' : Snap n D k} {T l : ℕ}

/-- **The end of a won claim**: `y` is the new settled robot at `u`. -/
structure WonEnd (S S' : Snap n D k) (N : ℕ) (ld : Fin k) (b u : Fin n) (T : ℕ) (y : Fin k) : Prop where
  stl : ∀ i, S.role i = .stl → (S.reg i).lab = (S.reg ld).lab → S'.reg i = { S.reg i with T := T } ∧ S'.pos i = S.pos i
  new : S'.reg y = stlReg (S.reg y).id (S.reg ld).lab N T { par := (S.reg ld).retp, sib := (S.reg ld).vf }
  npos : S'.pos y = u
  old : S.role y ≠ .stl
  ylab : S.role y ≠ .neu → (S.reg y).lab = (S.reg ld).lab
  yneu : S.role y = .neu → S.pos y = u
  mates : ∀ i, Mate S ld i → i ≠ y → S'.pos i = b ∧ (S'.reg i).probe ≠ 2 ∧ (S'.reg i).claim = 0 ∧
    S'.role i = .free ∧ Quiet (S'.reg i)
  back : ∀ i, S'.role i ≠ .neu → (S'.reg i).lab = (S.reg ld).lab →
    i = y ∨ (S.role i ≠ .neu ∧ (S.reg i).lab = (S.reg ld).lab)
  keep : ∀ i, S.role i ≠ .neu → S'.role i ≠ .neu ∧ (S'.reg i).lab = (S.reg i).lab
  neu : ∀ i, S'.role i = .neu → S'.pos i ≠ u
  lead : (y = ld ∧ ∀ i, ¬ Mate S ld i) ∨ (y ≠ ld ∧ ∃ x,
    S'.reg ld = { backReg (S.reg ld) x T with a1 := (S.reg ld).retp, a2 := (S.reg ld).vf, a3 := none } ∧
    S'.pos ld = b ∧ ((x = 2 ∧ S.role y = .neu) ∨ (x = 1 ∧ S.role y = .free)))

/-- **Round 6 of a won claim.** -/
theorem won_six (hsn : SlotRun sn N T₀) (h : Claims (sn 0) N T₀ ld b u q) {y : Fin k} {R : NodeRec}
    (hW : WonSt (sn 0) (sn 6) N ld u (T₀ + 6) 6 Y y R) (y0 : Y.lab = ((sn 0).reg ld).lab)
    (y1 : Y.role = .lead) (y2 : Y.cmd = .take) (y3 : Y.N = N) (y4 : Y.mode = .expand) (y5 : Y.probe = 0)
    (y6 : Y.claim = 2) : WonSt (sn 0) (sn 7) N ld u (T₀ + 7) 7 Y y R := by
  classical
  have h1 := hsn.lo
  have h2 := hsn.hi
  have h3 := hsn.div
  have hg := hsn.goods 6 (by omega)
  have hr' : (T₀ + 6) % 8 = 6 := by omega
  have hR := hsn.round 6 (by omega)
  have hO := hW.only h y1 y0 y2
  have hl : ((sn 6).reg ld).role = .lead := by rw [hW.reg]; exact y1
  have hfrc : ∀ i, (sn 0).role i = .free → ((sn 0).reg i).cmd = .no := fun i g =>
    (h.tree.rest i (by rw [g]; decide)).2.2.2.2
  have hS := stl_round (T := T₀ + 6) hR hg (by omega) (by omega) hW.new
    (quiet_of hO hW.mid h.near (Or.inr y2) hfrc)
  have hL : (sn 7).reg ld = { Y with T := T₀ + 7 } ∧ (sn 7).pos ld = u := by
    obtain ⟨co, hco, hreg, hpos⟩ := hR.step ld
    unfold outOf at hreg hpos
    rw [core_lead ((hg ld).lead hl) (by omega) (by omega), hr', hW.reg,
      leader_two (Y := { Y with T := T₀ + 6 }) (N := N) (T := T₀ + 6) y3 rfl (by omega) y4 (by omega) (by omega) y5 y6]
      at hreg hpos
    exact ⟨hreg, hpos.trans hW.pos⟩
  refine ⟨(obey_mid (T := T₀ + 6) (B' := (sn 0).reg) hR (hsn.graph 6 (by omega)) hg (by omega) (by omega) hr'
    (by omega) hW.mid h.near hO (fun i _ _ _ => (obeyed_none _ (Or.inr y2) _ _).symm) fun i _ => rfl).1,
    hL.1, hL.2, hS.1, hS.2.trans hW.npos, fun i g1 g2 g3 => ?_, fun i g1 => ?_, hW.one⟩
  · obtain ⟨g4, g5⟩ := hW.mate i g1 g2 g3
    obtain ⟨g6, g7⟩ := (mate_def h.tree i).1 g1
    obtain ⟨co, hco, hreg, hpos⟩ := hR.step i
    have hc := hco.good hg
    have hfr : ((sn 6).reg i).role = .free := by rw [g4]; exact g6
    unfold outOf at hreg hpos
    rw [core_free ((hg i).free hfr) hc (by omega) (by omega), hr', g4] at hreg hpos
    rw [free_hold (o := { (sn 0).reg i with claim := 0, T := T₀ + 6 }) (h.tree.rest i (by rw [g6]; decide)).2.2.1
      (h.away i g1) (by omega) (fun b hb => (good_cmd (hc b hb)).2) (fun c hc' g8 g9 => by
        obtain ⟨m, -, -, rfl⟩ := hco.mem.1 hc'
        rw [hO.one hW.mid m g8 (g9.trans g7), hW.reg]
        exact ⟨by rw [show ({ Y with T := T₀ + 6 } : Reg).cmd = .take from y2]; decide, fun _ => rfl⟩)] at hreg hpos
    exact ⟨hreg, hpos.trans g5⟩
  · by_cases c : (sn 6).role i = .neu
    · rcases (round_good hR hg (by omega) (by omega) i).2.2.2.2 c with ⟨-, c2⟩ | ⟨m, c1, c2, c3, -, c5⟩
      · rw [c2]; exact hW.neu i c
      · have c6 : ((sn 7).reg i).role = .neu := g1
        rw [c5] at c6; cases c6
    · exact absurd g1 ((round_good hR hg (by omega) (by omega) i).2.2.2.1 c).1

/-- **Round 7 of a won claim**, if the leader has not settled. -/
theorem won_seven (hsn : SlotRun sn N T₀) (h : Claims (sn 0) N T₀ ld b u q) {y : Fin k} {x : ℕ}
    (hW : WonSt (sn 0) (sn 7) N ld u (T₀ + 7) 7 (takeReg ((sn 0).reg ld) x) y
      { par := ((sn 0).reg ld).retp, sib := ((sn 0).reg ld).vf })
    (hy : (x = 2 ∧ (sn 0).role y = .neu ∧ (sn 0).pos y = u) ∨ (x = 1 ∧ Mate (sn 0) ld y)) :
    WonEnd (sn 0) (sn 8) N ld b u (T₀ + 8) y := by
  classical
  have h1 := hsn.lo
  have h2 := hsn.hi
  have h3 := hsn.div
  have hg := hsn.goods 7 (by omega)
  have hr' : (T₀ + 7) % 8 = 7 := by omega
  have hR := hsn.round 7 (by omega)
  have hG7 := hsn.graph 7 (by omega)
  have hO := hW.only h h.tree.lead rfl rfl
  have hl : ((sn 7).reg ld).role = .lead := by rw [hW.reg]; exact h.tree.lead
  have hrl := h.tree.rest ld (by rw [h.tree.lead]; decide)
  have hfrc : ∀ i, (sn 0).role i = .free → ((sn 0).reg i).cmd = .no := fun i g =>
    (h.tree.rest i (by rw [g]; decide)).2.2.2.2
  have hS := stl_round (T := T₀ + 7) hR hg (by omega) (by omega) hW.new
    (quiet_of hO hW.mid h.near (Or.inr rfl) hfrc)
  obtain ⟨o1, o2⟩ := claim_others hsn h (fun _ => Or.inl) hW.mid hO (Or.inr rfl)
  have hyr : (sn 0).role y ≠ .stl ∧ y ≠ ld ∧ ((sn 0).role y ≠ .neu → ((sn 0).reg y).lab = ((sn 0).reg ld).lab) ∧
      ((sn 0).role y = .neu → (sn 0).pos y = u) := by
    rcases hy with ⟨-, g1, g2⟩ | ⟨-, g1⟩
    · exact ⟨by rw [g1]; decide, (fun e => by rw [e, h.tree.lead] at g1; cases g1), fun g => absurd g1 g, fun _ => g2⟩
    · obtain ⟨g3, g4⟩ := (mate_def h.tree y).1 g1
      exact ⟨by rw [g3]; decide, h.mate_ne g1, fun _ => g4, fun g => by rw [g3] at g; cases g⟩
  have hhist := fun i => (slot_hist hsn 8 le_rfl i).2.2.1
  refine ⟨fun i g1 g2 => o1 i ?_ g1 g2, hS.1, hS.2.trans hW.npos, hyr.1, hyr.2.2.1, hyr.2.2.2, fun i g1 g2 => ?_,
    fun i g1 g2 => ?_, hhist, fun i g1 => ?_, Or.inr ⟨hyr.2.1, x, ?_, ?_, ?_⟩⟩
  · rintro ((e | e) | e)
    · rw [e, h.tree.lead] at g1; cases g1
    · rw [((mate_def h.tree i).1 e.1).1] at g1; cases g1
    · rw [e.1] at g1; cases g1
  · obtain ⟨g6, g7⟩ := (mate_def h.tree i).1 g1
    have q3 := h.tree.rest i (by rw [g6]; decide)
    have q4 := h.tree.rest2 i (by rw [g6]; decide)
    unfold Snap.role
    by_cases hp : (sn 0).pos i = u
    · obtain ⟨g4, g5⟩ := hW.mate i g1 hp g2
      obtain ⟨co, hco, hreg, hpos⟩ := hR.step i
      have hc := hco.good hg
      have hfr : ((sn 7).reg i).role = .free := by rw [g4]; exact g6
      unfold outOf at hreg hpos
      rw [core_free ((hg i).free hfr) hc (by omega) (by omega), hr', g4, g5] at hreg hpos
      rw [free_back (o := { (sn 0).reg i with claim := 0, T := T₀ + 7 }) (q := some q) q3.2.2.1
        (h.away i g1) (fun b hb => (good_cmd (hc b hb)).2) (fun c hc' g8 g9 => by
          obtain ⟨m, -, -, rfl⟩ := hco.mem.1 hc'
          rw [hO.one hW.mid m g8 (g9.trans g7), hW.reg]
          exact ⟨Or.inr ⟨rfl, rfl⟩, h.probe, rfl, h.retp⟩)
        ⟨_, hco.mem.2 ⟨ld, (h.mate_ne g1).symm, hW.pos.trans g5.symm, rfl⟩, hl, by rw [hW.reg]; exact g7.symm⟩]
        at hreg hpos
      rw [hreg]
      exact ⟨by rw [hpos, goTo_congr hG7]; exact goTo_back h, h.away i g1, rfl, g6, q3.2.2.1, q4.1, q3.2.2.2.2, q4.2⟩
    · have hnX : ¬ Near (sn 0) ld u i := by
        rintro ((e | e) | e)
        · exact h.mate_ne g1 e
        · exact hp e.2
        · exact hp e.2
      obtain ⟨g4, g5⟩ := o2 i hnX g1
      rw [g4]; exact ⟨g5, h.away i g1, (h.mates i g1 hp).2, g6, q3.2.2.1, q4.1, q3.2.2.2.2, q4.2⟩
  · by_cases c : (sn 0).role i = .neu
    · left
      by_cases c1 : (sn 0).pos i = u
      · exact hW.one i c c1
      · have hnX : ¬ Near (sn 0) ld u i := by
          rintro ((e | e) | e)
          · rw [e, h.tree.lead] at c; cases c
          · exact c1 e.2
          · exact c1 e.2
        obtain ⟨-, g5⟩ := obey_back hR hg (by omega) (by omega) hW.mid hO i hnX g1 g2
        unfold Snap.role at c
        rw [c] at g5; rcases g5 with g5 | g5 <;> cases g5
    · exact Or.inr ⟨c, (hhist i c).2.symm.trans g2⟩
  · by_cases c : (sn 7).role i = .neu
    · rcases (round_good hR hg (by omega) (by omega) i).2.2.2.2 c with ⟨-, c2⟩ | ⟨m, c1, c2, c3, -, c5⟩
      · rw [c2]; exact hW.neu i c
      · have c6 : ((sn 8).reg i).role = .neu := g1
        rw [c5] at c6; cases c6
    · exact absurd g1 ((round_good hR hg (by omega) (by omega) i).2.2.2.1 c).1
  · obtain ⟨co, hco, hreg, -⟩ := hR.step ld
    unfold outOf at hreg
    rw [core_lead ((hg ld).lead hl) (by omega) (by omega), hr', hW.reg,
      leader_back (Y := { takeReg ((sn 0).reg ld) x with T := T₀ + 7 }) h.mode h.probe rfl h.dmv] at hreg
    rw [hreg]; rfl
  · obtain ⟨co, hco, -, hpos⟩ := hR.step ld
    unfold outOf at hpos
    rw [core_lead ((hg ld).lead hl) (by omega) (by omega), hr', hW.reg,
      leader_back (Y := { takeReg ((sn 0).reg ld) x with T := T₀ + 7 }) h.mode h.probe rfl h.dmv, hW.pos] at hpos
    rw [hpos, show ({ takeReg ((sn 0).reg ld) x with T := T₀ + 7 } : Reg).mv = some q from h.retp, goTo_congr hG7]
    exact goTo_back h
  · rcases hy with ⟨g1, g2, -⟩ | ⟨g1, g2⟩
    · exact Or.inl ⟨g1, g2⟩
    · exact Or.inr ⟨g1, ((mate_def h.tree y).1 g2).1⟩

/-- **The leader settles itself**: there is neither a neutral nor an unsettled robot. -/
theorem won_done (hsn : SlotRun sn N T₀) (h : Claims (sn 0) N T₀ ld b u q) {i₀ : ℕ} {R : NodeRec}
    (hR0 : R = { par := ((sn 0).reg ld).retp, sib := ((sn 0).reg ld).vf }) (hi₀ : i₀ = ((sn 0).reg ld).id)
    (h5 : Cst (sn 0) (sn 5) ld u (T₀ + 5) 5 (stlReg i₀ ((sn 0).reg ld).lab N 0 R))
    (hm : ∀ i, ¬ Mate (sn 0) ld i) (hn : ∀ i, (sn 0).role i = .neu → (sn 0).pos i ≠ u) :
    WonEnd (sn 0) (sn 8) N ld b u (T₀ + 8) ld := by
  classical
  have h1 := hsn.lo
  have h2 := hsn.hi
  have h3 := hsn.div
  have hAt : ∀ i, AtU (sn 0) ld u i → i = ld := fun i hi => hi.resolve_right fun g => hm i g.1
  have hC : Cast N ((sn 0).reg ld).lab (· = ld) (sn 0).reg := h.cast hAt
  have hM5 : Mid (sn 0) (sn 5) ((sn 0).reg ld).lab (· = ld) (sn 0).reg (sn 0).pos (T₀ + 5) 5 := mid_mono h5.mid hAt
  -- no command in the tree
  have hq : ∀ r T, (sn r).reg ld = stlReg i₀ ((sn 0).reg ld).lab N T R →
      Mid (sn 0) (sn r) ((sn 0).reg ld).lab (· = ld) (sn 0).reg (sn 0).pos T r → ∀ i, (sn r).role i ≠ .neu →
      ((sn r).reg i).lab = ((sn 0).reg ld).lab → ((sn r).reg i).cmd = .no ∧ ((sn r).role i = .stl → ((sn r).reg i).trip ≠ 1) := by
    intro r T g1 hM i g2 g3
    by_cases e : i = ld
    · rw [e, g1]; exact ⟨rfl, fun _ => by simp [stlReg]⟩
    · obtain ⟨g4, g5⟩ := hM.back i e g2 g3
      rcases g5 with g5 | g5
      · rw [(hM.stl i e g5 g4).1]; exact ⟨(hC.stl i e g5 g4).cmd, fun _ => (hC.stl i e g5 g4).trip_ne⟩
      · exact absurd ((mate_def h.tree i).2 ⟨g5, g4⟩) (hm i)
  have hSt : ∀ r T, (sn r).reg ld = stlReg i₀ ((sn 0).reg ld).lab N T R →
      Mid (sn 0) (sn r) ((sn 0).reg ld).lab (· = ld) (sn 0).reg (sn 0).pos T r →
      Still (sn r) ((sn 0).reg ld).lab (· = ld) r := by
    intro r T g1 hM
    have hq' := hq r T g1 hM ld (by unfold Snap.role; rw [g1]; simp [stlReg]) (by rw [g1]; rfl)
    rintro i rfl
    exact fun _ _ => ⟨Or.inl hq'.1, fun g => ⟨hq'.2 g, by rw [g1]; simp [stlReg]⟩⟩
  have s5 : (sn 5).reg ld = stlReg i₀ ((sn 0).reg ld).lab N (T₀ + 5) R := h5.reg
  have st : ∀ r, 5 ≤ r → r < 7 → (sn r).reg ld = stlReg i₀ ((sn 0).reg ld).lab N (T₀ + r) R ∧ (sn r).pos ld = u ∧
      Mid (sn 0) (sn r) ((sn 0).reg ld).lab (· = ld) (sn 0).reg (sn 0).pos (T₀ + r) r →
      (sn (r + 1)).reg ld = stlReg i₀ ((sn 0).reg ld).lab N (T₀ + (r + 1)) R ∧ (sn (r + 1)).pos ld = u ∧
      Mid (sn 0) (sn (r + 1)) ((sn 0).reg ld).lab (· = ld) (sn 0).reg (sn 0).pos (T₀ + (r + 1)) (r + 1) := by
    rintro r g1 g2 ⟨g3, g4, g5⟩
    obtain ⟨g6, g7⟩ := stl_round (T := T₀ + r) (hsn.round r (by omega)) (hsn.goods r (by omega)) (by omega) (by omega)
      g3 fun i c1 c2 => ⟨Or.inl (hq r _ g3 g5 i c1 c2).1, (hq r _ g3 g5 i c1 c2).2⟩
    exact ⟨g6, g7.trans g4, mid_step (T := T₀ + r) (hsn.round r (by omega)) (hsn.graph r (by omega))
      (hsn.goods r (by omega)) (by omega) (by omega) (by omega) g2 g5 hC (hSt r _ g3 g5)⟩
  obtain ⟨e1, e2, e3⟩ := st 6 (by omega) (by omega) (st 5 (by omega) (by omega) ⟨s5, h5.pos, hM5⟩)
  have hg := hsn.goods 7 (by omega)
  have hR := hsn.round 7 (by omega)
  obtain ⟨g6, g7⟩ := stl_round (T := T₀ + 7) hR hg (by omega) (by omega)
      e1 fun i c1 c2 => ⟨Or.inl (hq 7 _ e1 e3 i c1 c2).1, (hq 7 _ e1 e3 i c1 c2).2⟩
  have hhist := fun i => (slot_hist hsn 8 le_rfl i).2.2.1
  refine ⟨fun i g1 g2 => ?_, by rw [g6, hi₀, hR0], g7.trans e2, by rw [h.tree.lead]; decide, fun _ => rfl,
    (fun g => by rw [h.tree.lead] at g; cases g), fun i g => absurd g (hm i), fun i c1 c2 => ?_, hhist, fun i c1 => ?_,
    Or.inl ⟨rfl, hm⟩⟩
  · have hne : i ≠ ld := by intro e; rw [e, h.tree.lead] at g1; cases g1
    obtain ⟨c1, c2⟩ := mid_stl (T := T₀ + 7) hR (hsn.graph 7 (by omega)) hg (by omega) (by omega) (by omega) e3 hC
      (hSt 7 _ e1 e3) i hne g1 g2
    rw [ite_eq_left rfl, endReg_plain (h.tree.home i g1).2.2] at c1
    refine ⟨c1, c2.trans ?_⟩
    unfold midPos
    split
    · rename_i h4
      obtain ⟨v, h6, h7⟩ := h.tree.paths i ⟨g1, fun _ => h4⟩
      exact tripPos_back (h.tree.home i g1).2.1 (tripPos_out (h.tree.home i g1).2.1 h6).2 h7
    · rfl
  · by_cases c : (sn 0).role i = .neu
    · have hne : i ≠ ld := by intro e; rw [e, h.tree.lead] at c; cases c
      obtain ⟨-, g5⟩ := mid_back (T := T₀ + 7) hR hg (by omega) (by omega) e3 (by
        rintro i rfl c3 _
        unfold Snap.role at c3; rw [e1] at c3; cases c3) i hne c1 c2
      unfold Snap.role at c
      rw [c] at g5; rcases g5 with g5 | g5 <;> cases g5
    · exact Or.inr ⟨c, (hhist i c).2.symm.trans c2⟩
  · by_cases c : (sn 0).role i = .neu
    · rcases (slot_hist hsn 8 le_rfl i).2.2.2 c with ⟨-, c2⟩ | ⟨c2, -⟩
      · rw [c2]; exact hn i c
      · exact absurd c1 c2
    · exact absurd c1 (hhist i c).1

/-- **The claim slot, if the node is won.** -/
theorem won_end (hsn : SlotRun sn N T₀) (h0 : Calm0 (sn 0)) (h : Claims (sn 0) N T₀ ld b u q)
    (hN : ∀ i i', (sn 0).role i = .neu → (sn 0).role i' = .neu → (sn 0).pos i = (sn 0).pos i' → i = i')
    (hL : ¬ Lost (sn 0) (sn 4) ld) : ∃ y, WonEnd (sn 0) (sn 8) N ld b u (T₀ + 8) y := by
  classical
  have h1 := hsn.lo
  have h2 := hsn.hi
  have hrl := h.tree.rest ld (by rw [h.tree.lead]; decide)
  have hNN := hrl.1
  have hcmd := hrl.2.2.2.2
  have s4 := claim_four hsn h
  have ho : (if Held (sn 0) u then 3 else 0) = 3 ↔ Held (sn 0) u := by split <;> simp [*]
  obtain ⟨t4, t4'⟩ := take_four hsn h0 4 le_rfl
  have hn4 : ∀ {co}, CoOf (sn 4) ld co → ((∃ c ∈ co, c.role = .neu) ↔ ∃ m, (sn 0).role m = .neu ∧ (sn 0).pos m = u) := by
    intro co hco
    constructor
    · rintro ⟨c, c1, c2⟩
      obtain ⟨m, -, c3, rfl⟩ := hco.mem.1 c1
      by_cases c4 : (sn 0).role m = .neu
      · exact ⟨m, c4, (t4' m c4).2.symm.trans (c3.trans s4.pos)⟩
      · exact absurd c2 ((slot_hist hsn 4 (by omega) m).2.2.1 c4).1
    · rintro ⟨m, c1, c2⟩
      obtain ⟨c3, c4⟩ := t4' m c1
      exact ⟨_, hco.mem.2 ⟨m, (fun e => by rw [e, h.tree.lead] at c1; cases c1), c4.trans (c2.trans s4.pos.symm), rfl⟩,
        by rw [c3]; exact c1⟩
  have hf4 : ∀ {co}, CoOf (sn 4) ld co → ∀ t o, (nfree ({ (sn 0).reg ld with ok := o, T := t } : Reg) co = 0 ↔ ∀ i, ¬ Mate (sn 0) ld i) := by
    intro co hco t o
    unfold nfree
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    constructor
    · intro g i hi
      obtain ⟨m, c1, c2⟩ := h.some ⟨i, hi⟩
      obtain ⟨c3, c4⟩ := s4.mate m c1 c2
      refine g _ (hco.mem.2 ⟨m, h.mate_ne c1, c4.trans s4.pos.symm, rfl⟩) ?_
      rw [c3]; exact c1
    · intro g c hc c1
      obtain ⟨m, -, -, rfl⟩ := hco.mem.1 hc
      unfold mate at c1
      simp only [Bool.and_eq_true, beq_iff_eq] at c1
      by_cases c4 : AtU (sn 0) ld u m
      · rcases c4 with c4 | c4
        · rw [c4, s4.reg] at c1; exact absurd (c1.1.1.symm.trans h.tree.lead) (by decide)
        · exact g m c4.1
      · obtain ⟨c5, c6 | c6⟩ := s4.mid.back m c4 (by unfold Snap.role; rw [c1.1.1]; decide) c1.1.2
        · rw [(s4.mid.stl m c4 c6 c5).1] at c1; exact absurd (c1.1.1.symm.trans c6) (by decide)
        · exact g m ((mate_def h.tree m).2 ⟨c6, c5⟩)
  have hlead4 : ∀ {co}, CoOf (sn 4) ld co → ∀ deg rv,
      leader deg rv { ({ (sn 0).reg ld with ok := if Held (sn 0) u then 3 else 0 } : Reg) with T := T₀ + 4 } co 4 =
      (if (∀ b ∈ co, b.role ≠ .neu) ∧ (∀ i, ¬ Mate (sn 0) ld i) then
        becomeSet { (sn 0).reg ld with T := T₀ + 4 } {} ((sn 0).reg ld).retp ((sn 0).reg ld).vf
        else takeReg { (sn 0).reg ld with T := T₀ + 4 } (if ∃ b ∈ co, b.role = .neu then 2 else 1), none) := by
    intro co hco deg rv
    rw [leader_claim3 (N := N) (T := T₀ + 4) (by exact hNN) rfl (by omega) (by exact h.mode) (by omega)
      (by exact h.probe) (by exact h.claim), away_won (fun g => hL ((beaten_iff h ho s4 hco).1 g))]
    simp only [hf4 hco]
    rfl
  by_cases hC : (∀ i, (sn 0).role i = .neu → (sn 0).pos i ≠ u) ∧ ∀ i, ¬ Mate (sn 0) ld i
  · refine ⟨ld, won_done hsn h rfl rfl (s4.step (r := 4) hsn h (by omega) h.tree.lead hcmd rfl rfl fun co hco deg rv => ?_) hC.2 hC.1⟩
    have hnn : ∀ c ∈ co, c.role ≠ .neu := by
      intro c c1 c2
      obtain ⟨m, c3, c4⟩ := (hn4 hco).1 ⟨c, c1, c2⟩
      exact hC.1 m c3 c4
    rw [hlead4 hco, ite_eq_left ⟨hnn, hC.2⟩]
    unfold becomeSet stlReg; simp only [hNN]
  · by_cases hA : ∃ m, (sn 0).role m = .neu ∧ (sn 0).pos m = u
    · obtain ⟨y, y1, y2⟩ := hA
      have s5 : Cst (sn 0) (sn 5) ld u (T₀ + 5) 5 (takeReg ((sn 0).reg ld) 2) := by
        refine s4.step (r := 4) hsn h (by omega) h.tree.lead hcmd rfl rfl fun co hco deg rv => ?_
        have := (hn4 hco).2 ⟨y, y1, y2⟩
        rw [hlead4 hco, ite_eq_left this, ite_eq_right]
        · rfl
        · rintro ⟨g, -⟩; obtain ⟨c, c1, c2⟩ := this; exact g c c1 c2
      have w6 := won_five hsn h0 h hN s4.pos s5 h.tree.lead rfl hNN h.mode h.probe rfl (Or.inl ⟨y1, y2⟩)
      exact ⟨y, won_seven hsn h (won_six hsn h w6 rfl h.tree.lead rfl hNN h.mode h.probe rfl) (Or.inl ⟨rfl, y1, y2⟩)⟩
    · have hA' : ∀ i, (sn 0).role i = .neu → (sn 0).pos i ≠ u := fun i g1 g2 => hA ⟨i, g1, g2⟩
      have hm : ∃ i, Mate (sn 0) ld i := by
        by_contra g; exact hC ⟨hA', fun i hi => g ⟨i, hi⟩⟩
      obtain ⟨y, y1, y2⟩ := h.some hm
      have s5 : Cst (sn 0) (sn 5) ld u (T₀ + 5) 5 (takeReg ((sn 0).reg ld) 1) := by
        refine s4.step (r := 4) hsn h (by omega) h.tree.lead hcmd rfl rfl fun co hco deg rv => ?_
        rw [hlead4 hco, ite_eq_right (fun g => hA ((hn4 hco).1 g)), ite_eq_right (fun g => g.2 y y1)]
        try rfl
      have w6 := won_five hsn h0 h hN s4.pos s5 h.tree.lead rfl hNN h.mode h.probe rfl (Or.inr ⟨hA', y1, y2⟩)
      exact ⟨y, won_seven hsn h (won_six hsn h w6 rfl h.tree.lead rfl hNN h.mode h.probe rfl) (Or.inr ⟨rfl, y1⟩)⟩
end

section
/-! ## The step of the tree in the claim slot -/

variable {N T T' j p q : ℕ} {ld y : Fin k} {b u : Fin n} {S S' : Snap n D k} {w r : Site k} {τ : Kids (Site k)}
  {pre post : List (Visit (Site k))} {v : Visit (Site k)}

/-- The tree and the tour while the leader is away with a claim: the first child of `w` is the new port `p`,
and the tree without the new leaf has the first child `vf` there. -/
structure ClaimTree (S : Snap n D k) (N : ℕ) (ld : Fin k) (b u : Fin n) (w r : Site k) (τ : Kids (Site k))
    (pre : List (Visit (Site k))) (v : Visit (Site k)) (post : List (Visit (Site k))) (p : ℕ) : Prop where
  site : OwnSite S (S.reg ld).lab w
  node : sitePos S w = some b
  tree : TreeInv S (S.reg ld).lab (some (w, (S.reg ld).vf)) False r τ
  len : τ.sites.length = (S.reg ld).t
  crew : crew S (S.reg ld).lab = (S.reg ld).s
  ev : (S.reg ld).ev = .no
  cov : covered τ = ((S.reg ld).t - (S.reg ld).added) / 2
  quota : (S.reg ld).quota = ((S.reg ld).t - (S.reg ld).added + 3) / 4
  add : (S.reg ld).added < (S.reg ld).quota
  lt : (S.reg ld).t < (S.reg ld).s
  small : (S.reg ld).s < 2 * N
  tour : τ.tour = pre ++ v :: post
  vsite : v.site = w
  dep : (S.reg ld).dep = v.dep
  down : (S.reg ld).down = v.came.isNone
  first : v.came = none
  closed : ∀ z ∈ pre, z.came = none →
    ∃ x, sitePos S z.site = some x ∧ ClosedTo S (S.reg ld).lab x (S.G.degree x)
  off : (S.reg ld).off < S.G.degree b
  offs : ClosedTo S (S.reg ld).lab b (S.reg ld).off
  kid : (siteRec S w).kid = some p
  clp : (S.reg ld).clp = some p
  retp : (S.reg ld).retp = some (revN (S.G.rev b) p)
  hop : S.hop b p = some u

theorem tour_own' {l : ℕ} {fix : Option (Site k × Option ℕ)} {door : Prop} (hT : TreeInv S l fix door r τ)
    (h : v ∈ τ.tour) : OwnSite S l v.site ∧ ∀ c, v.came = some c → OwnSite S l c := by
  obtain ⟨a, ha, -⟩ := hT.shape
  have hs : ∀ x, x = r ∨ x ∈ a.sites → OwnSite S l x := by
    intro x hx; refine (hT.all x).1 ?_; rw [ha]; simpa [Kids.sites] using hx
  rw [ha] at h
  simp only [Kids.tour, List.mem_cons] at h
  rcases h with rfl | h
  · exact ⟨hs _ (Or.inl rfl), fun c h => by cases h⟩
  · obtain ⟨h1, h2⟩ := walk_site a r 0 v h
    exact ⟨hs _ h1, fun c hc => hs _ (Or.inr (h2 c hc))⟩

theorem closedTo_mono (hG : S'.G = S.G) {l : ℕ} {x : Fin n} {d : ℕ} (hO : ∀ x, Own S l x → Own S' l x)
    (h : ClosedTo S l x d) : ClosedTo S' l x d := by
  intro p hp
  obtain ⟨u, h1, h2⟩ := h p hp
  exact ⟨u, (hop_congr hG x p).trans h1, hO u h2⟩

theorem WonEnd.site (hW : WonEnd S S' N ld b u T y) (hG : S'.G = S.G) {x : Site k}
    (hx : OwnSite S (S.reg ld).lab x) :
    OwnSite S' (S.reg ld).lab x ∧ sitePos S' x = sitePos S x ∧ siteRec S' x = siteRec S x := by
  obtain ⟨i, c⟩ := x
  obtain ⟨h1, h2⟩ := hW.stl i hx.1.1 hx.2
  obtain ⟨h3, h4, h5⟩ := site_same (l := (S.reg ld).lab) hG h1 h2 c
  exact ⟨h3.2 hx, h5, h4⟩

/-- The robots of the tree that are not in the way: who is settled at the end. -/
theorem WonEnd.sites (hW : WonEnd S S' N ld b u T' y) (h : Claims S N T ld b u q) (hG : S'.G = S.G) (x : Site k) :
    OwnSite S' (S.reg ld).lab x ↔ OwnSite S (S.reg ld).lab x ∨ x = (y, false) := by
  constructor
  · intro hx
    obtain ⟨i, c⟩ := x
    have h1 : S'.role i = .stl := hx.1.1
    by_cases e : i = y
    · subst e
      right
      cases c with
      | false => rfl
      | true => have := hx.1.2 rfl; rw [show ((i, true) : Site k).1 = i from rfl, hW.new] at this; cases this
    · left
      obtain ⟨h2, h3⟩ := (hW.back i (by rw [h1]; decide) hx.2).resolve_left e
      cases h4 : S.role i with
      | neu => exact absurd h4 h2
      | stl =>
        obtain ⟨g1, g2⟩ := hW.stl i h4 h3
        exact (site_same (l := (S.reg ld).lab) hG g1 g2 c).1.1 hx
      | free =>
        have := (hW.mates i ((mate_def h.tree i).2 ⟨h4, h3⟩) e).2.2.2.1
        rw [h1] at this; cases this
      | lead =>
        have h5 := h.tree.only i h4 h3
        rcases hW.lead with ⟨g, -⟩ | ⟨-, z, g, -⟩
        · exact absurd (h5.trans g.symm) e
        · unfold Snap.role at h1
          rw [h5, g] at h1; exact absurd (h.tree.lead.symm.trans h1) (by decide)
  · rintro (hx | rfl)
    · exact (hW.site hG hx).1
    · refine ⟨⟨?_, fun g => by cases g⟩, ?_⟩
      · unfold Snap.role; dsimp only; rw [hW.new]; rfl
      · dsimp only; rw [hW.new]; rfl

theorem WonEnd.own (hW : WonEnd S S' N ld b u T' y) (h : Claims S N T ld b u q) (hG : S'.G = S.G) (x : Fin n) :
    Own S' (S.reg ld).lab x ↔ Own S (S.reg ld).lab x ∨ x = u := by
  constructor
  · rintro ⟨z, h1, h2⟩
    rcases (hW.sites h hG z).1 h1 with g | rfl
    · exact Or.inl ⟨z, g, (hW.site hG g).2.1.symm.trans h2⟩
    · right
      have : sitePos S' (y, false) = some (S'.pos y) := rfl
      rw [this, hW.npos] at h2; exact (Option.some.inj h2).symm
  · rintro (⟨z, h1, h2⟩ | rfl)
    · exact ⟨z, (hW.site hG h1).1, (hW.site hG h1).2.1.trans h2⟩
    · exact ⟨(y, false), (hW.sites h hG _).2 (Or.inr rfl), by
        have : sitePos S' (y, false) = some (S'.pos y) := rfl
        rw [this, hW.npos]⟩

/-- **The tree with its new leaf.** -/
theorem WonEnd.tree (hW : WonEnd S S' N ld b u T' y) (h : Claims S N T ld b u q) (hG : S'.G = S.G)
    (hC : ClaimTree S N ld b u w r τ pre v post p) :
    TreeInv S' (S.reg ld).lab none False r (graft w (y, false) τ) := by
  refine treeInv_graft (c := (y, false)) hG hC.tree hC.site hC.node hC.hop hC.kid ?_ (fun g => hW.old g.1.1) ?_
    (hW.sites h hG) fun x hx => (hW.site hG hx).2
  · have : sitePos S' (y, false) = some (S'.pos y) := rfl
    rw [this, hW.npos]
  · have : siteRec S' (y, false) = (S'.reg y).rec0 := rfl
    rw [this, hW.new, hC.retp]; rfl

/-- **`SiteStep` of a won claim.** -/
theorem won_sites (hG : S'.G = S.G) (h : Claims S N T ld b u q) (hW : WonEnd S S' N ld b u T' y)
    (hx : ∀ z, IsSite S' z → sitePos S' z = some u → z = (y, false)) :
    SyncLinearCover.SiteStep S S' (S.reg ld).lab := by
  have hyp : sitePos S' (y, false) = some u := by
    have : sitePos S' (y, false) = some (S'.pos y) := rfl
    rw [this, hW.npos]
  have hy1 : S'.role y = .stl := by unfold Snap.role; rw [hW.new]; rfl
  have hstl : ∀ i, S'.role i = .stl → (S'.reg i).lab = (S.reg ld).lab → i ≠ y →
      S.role i = .stl ∧ S'.reg i = { S.reg i with T := T' } ∧ S'.pos i = S.pos i := by
    intro i h1 h2 h3
    have h4 : OwnSite S (S.reg ld).lab (i, false) :=
      ((hW.sites h hG (i, false)).1 ⟨⟨h1, fun g => by cases g⟩, h2⟩).resolve_right fun g => h3 (congrArg Prod.fst g)
    exact ⟨h4.1.1, hW.stl i h4.1.1 h4.2⟩
  refine ⟨fun x z h1 h2 => ⟨x, (hW.site hG h1).1, (hW.site hG h1).2.1.trans h2⟩, fun z x h1 h2 => ?_,
    fun z z' x h1 h2 h3 h4 => ?_, fun i h1 h2 h3 => ?_, fun i h1 h2 => ?_, fun i h1 h2 => ?_, fun i h1 => ?_⟩
  · rcases (hW.sites h hG z).1 h1 with g | rfl
    · exact Or.inl ⟨z, g, (hW.site hG g).2.1.symm.trans h2⟩
    · rw [hyp] at h2; obtain rfl := Option.some.inj h2
      exact Or.inr ⟨hx, hW.neu⟩
  · rcases (hW.sites h hG z).1 h1 with g | rfl <;> rcases (hW.sites h hG z').1 h2 with g' | rfl
    · exact h.tree.apart z z' x g.1 g'.1 ((hW.site hG g).2.1.symm.trans h3) ((hW.site hG g').2.1.symm.trans h4)
    · rw [hyp] at h4; obtain rfl := Option.some.inj h4
      exact absurd ⟨z, g, (hW.site hG g).2.1.symm.trans h3⟩ h.new
    · rw [hyp] at h3; obtain rfl := Option.some.inj h3
      exact absurd ⟨z', g', (hW.site hG g').2.1.symm.trans h4⟩ h.new
    · rfl
  · obtain rfl := (hW.back i h2 h3).resolve_right fun g => g.1 h1
    exact ⟨hy1, hW.npos.trans (hW.yneu h1).symm⟩
  · by_cases e : i = y
    · rw [e, hW.new]; exact ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨h3, h4⟩ := (hW.back i h1 h2).resolve_left e
      cases h5 : S.role i with
      | neu => exact absurd h5 h3
      | stl =>
        rw [(hW.stl i h5 h4).1]
        have q3 := h.tree.rest i h3
        have q4 := h.tree.rest2 i h3
        exact ⟨q3.2.2.1, q4.1, q3.2.2.2.2, q4.2⟩
      | free => exact (hW.mates i ((mate_def h.tree i).2 ⟨h5, h4⟩) e).2.2.2.2
      | lead =>
        have h6 := h.tree.only i h5 h4
        rcases hW.lead with ⟨g, -⟩ | ⟨-, z, g, -⟩
        · exact absurd (h6.trans g.symm) e
        · rw [h6, g]; exact ⟨(h.tree.rest ld (by rw [h.tree.lead]; decide)).2.2.1, rfl, rfl, rfl⟩
  · by_cases e : i = y
    · rw [e, hW.new]; simp [stlReg]
    · obtain ⟨g1, g2, -⟩ := hstl i h1 h2 e
      rw [g2]; exact h.tree.home i g1
  · rcases (hW.sites h hG _).1 h1 with g | g
    · obtain ⟨z, g1, g2⟩ := h.tree.paths i g.1
      obtain ⟨g3, g4⟩ := hW.stl i g.1.1 g.2
      refine ⟨z, (hW.site hG g).2.1.trans g1, ?_⟩
      rw [pathEnd_congr hG, g4, g3]; exact g2
    · cases g

/-- The robots of the tree after a won claim. -/
theorem WonEnd.crew (hW : WonEnd S S' N ld b u T' y) :
    crew S' (S.reg ld).lab = crew S (S.reg ld).lab + if S.role y = .neu then 1 else 0 := by
  classical
  have hy1 : S'.role y ≠ .neu ∧ (S'.reg y).lab = (S.reg ld).lab := by
    unfold Snap.role; rw [hW.new]; exact ⟨by simp [stlReg], rfl⟩
  unfold SyncLinearGrow.crew
  by_cases e : S.role y = .neu
  · rw [ite_eq_left e, ← Finset.card_insert_of_notMem (a := y) (by simp [e])]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨g1, g2⟩; exact hW.back i g1 g2
    · rintro (rfl | ⟨g1, g2⟩)
      · exact hy1
      · exact ⟨(hW.keep i g1).1, (hW.keep i g1).2.trans g2⟩
  · rw [ite_eq_right e, Nat.add_zero]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨g1, g2⟩
      rcases hW.back i g1 g2 with rfl | g
      · exact ⟨e, hW.ylab e⟩
      · exact g
    · rintro ⟨g1, g2⟩; exact ⟨(hW.keep i g1).1, (hW.keep i g1).2.trans g2⟩

/-- A leader that settles has no robot with two homes in its tree. -/
theorem done_two (h : Claims S N T ld b u q) (hC : ClaimTree S N ld b u w r τ pre v post p)
    (hm : ∀ i, ¬ Mate S ld i) (i : Fin k) : ¬ OwnSite S (S.reg ld).lab (i, true) := by
  intro hi
  have hw := hC.site
  have hT : TreeInv (put S w (kidRec (S.reg ld).vf)) (S.reg ld).lab none False r τ := by
    refine treeInv_congr (S := S) (fix := some (w, (S.reg ld).vf)) (door := False) rfl (fun x => put_ownSite x)
      (fun x hx => ?_) (fun g => g.elim) (fun _ x hx => ?_) hC.tree
    · rw [put_sitePos, put_siteRec]
      unfold kidOf
      dsimp only
      rw [put_siteRec]
      by_cases e : x = w
      · subst e; simp [kidRec]
      · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]; simp
    · have hx := (put_ownSite x).1 hx
      rw [put_siteRec]
      split
      · rename_i e; exact hC.tree.noDoors id w hw
      · exact hC.tree.noDoors id x hx
  have key := crew_le (ld := ld) hT (fun m g1 g2 => h.tree.only m (by rw [put_role] at g1; exact g1)
      (by rw [put_lab] at g2; exact g2))
    (fun m g1 g2 => hm m ((mate_def h.tree m).2 ⟨by rw [put_role] at g1; exact g1, by rw [put_lab] at g2; exact g2⟩))
    {i} (fun m g => by rw [Finset.mem_singleton.1 g]; exact (put_ownSite _).2 hi)
  rw [put_crew, Finset.card_singleton, hC.len, hC.crew] at key
  have := hC.lt
  omega

/-- **The step of a tree that wins its claim.** -/
theorem won_step (hG : S'.G = S.G) (h : Claims S N T ld b u q) (hW : WonEnd S S' N ld b u T' y)
    (hC : ClaimTree S N ld b u w r τ pre v post p)
    (hx : ∀ z, IsSite S' z → sitePos S' z = some u → z = (y, false)) :
    SyncLinearCover.TreeStep S S' N j ld := by
  classical
  refine ⟨won_sites hG h hW hx, fun _ => ?_⟩
  have hT := hW.tree h hG hC
  have hOwn : ∀ x, Own S (S.reg ld).lab x → Own S' (S.reg ld).lab x := fun x g => (hW.own h hG x).2 (Or.inl g)
  rcases hW.lead with ⟨e, hm⟩ | ⟨hne, z, hreg, hpos, hz⟩
  · right
    subst e
    refine ⟨by unfold Snap.role; rw [hW.new]; rfl, fun i h1 h2 => ?_, _, _, hT⟩
    by_cases e : i = y
    · unfold Snap.role; rw [e, hW.new]; exact ⟨rfl, rfl⟩
    · obtain ⟨h3, h4⟩ := (hW.back i h1 h2).resolve_left e
      have h5 : S.role i = .stl := by
        cases h5 : S.role i with
        | neu => exact absurd h5 h3
        | stl => rfl
        | free => exact absurd ((mate_def h.tree i).2 ⟨h5, h4⟩) (hm i)
        | lead => exact absurd (h.tree.only i h5 h4) e
      unfold Snap.role
      rw [(hW.stl i h5 h4).1]
      refine ⟨h5, ?_⟩
      by_contra h6
      exact done_two h hC hm i ⟨⟨h5, fun _ => by simpa using h6⟩, h4⟩
  · left
    have hlab : (S'.reg ld).lab = (S.reg ld).lab := by rw [hreg]; rfl
    have hz0 : z ≠ 0 := by omega
    have hcl : (S'.reg ld).claim = 4 := by rw [hreg]; rfl
    have hokz : (S'.reg ld).ok = z := by rw [hreg]; rfl
    refine ⟨by unfold Snap.role; rw [hreg]; exact h.tree.lead, ?_, fun g => by rw [hcl] at g; cases g⟩
    have hs := hW.site hG hC.site
    have hwτ : w ∈ τ.sites := (hC.tree.all w).2 hC.site
    obtain ⟨post', hpost⟩ := graft_tour (w := w) (c := ((y, false) : Site k)) τ hC.tree.nodup hC.tour hC.vsite hC.first
    have hprobe : (S'.reg ld).probe = 0 := by rw [hreg]; exact h.probe
    have hcw := hW.crew
    unfold LeadInv
    refine ⟨b, w, r, graft w (y, false) τ, by rw [hlab]; exact hs.1, hs.2.1.trans hC.node, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ite_eq_right (by rw [hprobe, hcl]; decide)]; exact hpos
    · rw [ite_eq_right (by rw [hcl, hokz]; omega), hlab]
      have : ((S'.reg ld).ev = .meet) = False := by
        rw [hreg]; exact eq_false (by rw [show ({ backReg (S.reg ld) z T' with a1 := (S.reg ld).retp, a2 := (S.reg ld).vf, a3 := none } : Reg).ev = (S.reg ld).ev from rfl, hC.ev]; decide)
      rw [this]; exact hT
    · rw [(graft_perm τ hC.tree.nodup hwτ).length_eq, ite_eq_left ⟨hcl, by rw [hokz]; exact hz0⟩, List.length_cons, hC.len, hreg]; rfl
    · change SyncLinearGrow.crew S' (S'.reg ld).lab = _
      rw [hlab, hcw, hC.crew, hcl, hokz, hreg]
      congr 1
      rcases hz with ⟨g1, g2⟩ | ⟨g1, g2⟩
      · simp [g1, g2]
      · simp [g1, g2]
    · rw [hreg]; exact eventOk_no hC.ev hC.lt hC.small
    · rw [show (S'.reg ld).mode = .expand by rw [hreg]; exact h.mode]
      change ExpandInv S' ld b w (graft w (y, false) τ)
      unfold ExpandInv
      dsimp only
      rw [hlab, hG]
      refine ⟨by rw [hreg]; exact hC.ev, by rw [covered_graft hC.tree.nodup hwτ rfl, hreg]; exact hC.cov,
        by rw [hreg]; exact hC.quota, by rw [hreg]; exact hC.add,
        ⟨pre, v, post', hpost, hC.vsite, ⟨by rw [hreg]; exact hC.dep, by rw [hreg]; exact hC.down,
          fun g => absurd hC.first g⟩, fun z hz hz' => ?_, fun g => absurd hC.first g⟩, Or.inr ⟨by rw [hreg]; exact hC.off,
          by rw [hreg]; exact h.scan, ?_, Or.inr ⟨hprobe, p, u, by rw [hreg]; exact hC.clp, by rw [hs.2.2]; exact hC.kid,
            by rw [hreg]; exact hC.retp, (hop_congr hG b p).trans hC.hop, Or.inr ?_⟩⟩⟩
      · obtain ⟨x, g1, g2⟩ := hC.closed z hz hz'
        have g3 : OwnSite S (S.reg ld).lab z.site := by
          refine (tour_own' hC.tree ?_).1
          rw [hC.tour]; exact List.mem_append_left _ hz
        exact ⟨x, (hW.site hG g3).2.1.trans g1, closedTo_mono hG hOwn g2⟩
      · rw [show (S'.reg ld).off = (S.reg ld).off by rw [hreg]; rfl]; exact closedTo_mono hG hOwn hC.offs
      · unfold ClaimBack
        dsimp only
        rw [hlab, hokz]
        refine ⟨hcl, fun i hi => ?_, by omega, fun g => absurd g hz0, fun _ => ⟨y, (hW.sites h hG _).2 (Or.inr rfl), ?_, ?_, ?_, ?_⟩⟩
        · unfold Mate mate at hi
          simp only [Bool.and_eq_true, beq_iff_eq, hlab] at hi
          have g1 : S'.role i = .free := hi.1.1
          have hiy : i ≠ y := by
            intro e; unfold Snap.role at g1; rw [e, hW.new] at g1; cases g1
          obtain ⟨g2, g3⟩ := (hW.back i (by rw [g1]; decide) hi.1.2).resolve_left hiy
          have g4 : S.role i = .free := by
            cases h5 : S.role i with
            | neu => exact absurd h5 g2
            | free => rfl
            | stl => unfold Snap.role at g1; rw [(hW.stl i h5 g3).1] at g1; exact absurd (h5.symm.trans g1) (by decide)
            | lead =>
              unfold Snap.role at g1; rw [h.tree.only i h5 g3, hreg] at g1
              exact absurd (h.tree.lead.symm.trans g1) (by decide)
          obtain ⟨g5, g6, g7, -⟩ := hW.mates i ((mate_def h.tree i).2 ⟨g4, g3⟩) hiy
          exact ⟨g5, g6, g7⟩
        · have : sitePos S' (y, false) = some (S'.pos y) := rfl
          rw [this, hW.npos]
        · rw [hW.new]; rfl
        · rw [hW.new]; rfl
        · rw [hW.new, hreg]; rfl

theorem treeStep_at (hA : TreeAt S N T (S.reg ld).lab ld) (hG : S'.G = S.G) (hN : TreeNext S S' N j ld) :
    SyncLinearCover.TreeStep S S' N j ld := by
  obtain ⟨σ, hM⟩ := hN.sites
  refine ⟨SyncLinearCover.siteStep_of_moved hA.apart hM (fun i h1 h2 => ((hN.same i).1 ⟨h1, h2⟩).1) hN.still
    (fun i h1 h2 => (hN.home i h1 h2).1) fun i hi => ?_, hN.next⟩
  obtain ⟨T, g1, g2⟩ := (hN.home i hi.1.1 hi.2).2 (hi.1.2 rfl)
  obtain ⟨g3, -, g4⟩ := site_same (l := (S.reg ld).lab) hG g1 g2 true
  obtain ⟨u, q1, q2⟩ := hA.paths i (g3.1 hi).1
  refine ⟨u, g4.trans q1, ?_⟩
  rw [pathEnd_congr hG, g2, g1]; exact q2

/-- **The step of a tree that loses its claim**: another tree has the node at the end of the slot. -/
theorem lost_step (hG : S'.G = S.G) (h : Claims S N T ld b u q) (h8 : Still8 S S' (S.reg ld).lab ld T')
    (hreg : S'.reg ld = backReg (S.reg ld) 0 T') (hpos : S'.pos ld = b)
    (hm : ∀ i, Mate S ld i → S'.pos i = b ∧ (S'.reg i).probe ≠ 2 ∧ (S'.reg i).claim = 0)
    (hC : ClaimTree S N ld b u w r τ pre v post p)
    (hF : (∀ x, Foreign S (S.reg ld).lab x → Foreign S' (S.reg ld).lab x) → Foreign S' (S.reg ld).lab u) :
    SyncLinearCover.TreeStep S S' N j ld := by
  classical
  have hM := h8.moved h.tree hG
  have hOwn : ∀ x, Own S' (S.reg ld).lab x ↔ Own S (S.reg ld).lab x := fun x => hM.own_iff x
  have hs : ∀ x, OwnSite S (S.reg ld).lab x → OwnSite S' (S.reg ld).lab x ∧ siteRec S' x = siteRec S x ∧
      sitePos S' x = sitePos S x := fun x hx => hM.own x hx
  have ho : ∀ x, OwnSite S' (S.reg ld).lab x ↔ OwnSite S (S.reg ld).lab x := by
    intro x
    refine ⟨fun hx => ?_, fun hx => (hs x hx).1⟩
    obtain ⟨z, g1, g2⟩ := hM.onto x hx
    exact g2 ▸ g1
  refine treeStep_at h.tree hG (h8.next h.tree hG (by rw [hreg]; rfl) fun hFF => ?_)
  have hlab : (S'.reg ld).lab = (S.reg ld).lab := by rw [hreg]; rfl
  have hcl : (S'.reg ld).claim = 4 := by rw [hreg]; rfl
  have hok : (S'.reg ld).ok = 0 := by rw [hreg]; rfl
  have hprobe : (S'.reg ld).probe = 0 := by rw [hreg]; exact h.probe
  obtain ⟨s1, s2, s3⟩ := hs w hC.site
  unfold LeadInv
  refine ⟨b, w, r, τ, by rw [hlab]; exact s1, s3.trans hC.node, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ite_eq_right (by rw [hprobe, hcl]; decide)]; exact hpos
  · rw [ite_eq_left (Or.inr ⟨hcl, hok⟩), hlab]
    have e1 : ((S'.reg ld).ev = .meet) = False := by
      rw [hreg]; exact eq_false (by rw [show (backReg (S.reg ld) 0 T').ev = (S.reg ld).ev from rfl, hC.ev]; decide)
    rw [e1, show (S'.reg ld).vf = (S.reg ld).vf by rw [hreg]; rfl]
    refine treeInv_congr (S := S) (door := False) hG ho (fun x hx => ?_) (fun g => g.elim) (fun _ x hx => ?_) hC.tree
    · obtain ⟨-, g2, g3⟩ := hs x hx
      unfold kidOf; dsimp only
      rw [g2, g3]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have hx := (ho x).1 hx
      rw [(hs x hx).2.1]; exact hC.tree.noDoors id x hx
  · rw [ite_eq_right (by rw [hok]; simp), hC.len, hreg]; rfl
  · rw [ite_eq_right (by rw [hok]; simp), Nat.add_zero]
    change SyncLinearGrow.crew S' (S'.reg ld).lab = _
    rw [hlab, show SyncLinearGrow.crew S' (S.reg ld).lab = SyncLinearGrow.crew S (S.reg ld).lab from by
      unfold SyncLinearGrow.crew; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h8.same i, hC.crew, hreg]; rfl
  · rw [hreg]; exact eventOk_no hC.ev hC.lt hC.small
  · rw [show (S'.reg ld).mode = .expand by rw [hreg]; exact h.mode]
    change ExpandInv S' ld b w τ
    unfold ExpandInv
    dsimp only
    rw [hlab, hG]
    refine ⟨by rw [hreg]; exact hC.ev, by rw [hreg]; exact hC.cov, by rw [hreg]; exact hC.quota,
      by rw [hreg]; exact hC.add, ⟨pre, v, post, hC.tour, hC.vsite, ⟨by rw [hreg]; exact hC.dep,
        by rw [hreg]; exact hC.down, fun g => absurd hC.first g⟩, fun z hz hz' => ?_, fun g => absurd hC.first g⟩,
      Or.inr ⟨by rw [hreg]; exact hC.off, by rw [hreg]; exact h.scan, ?_, Or.inr ⟨hprobe, p, u, by rw [hreg]; exact hC.clp,
        by rw [s2]; exact hC.kid, by rw [hreg]; exact hC.retp, (hop_congr hG b p).trans hC.hop, Or.inr ?_⟩⟩⟩
    · obtain ⟨x, g1, g2⟩ := hC.closed z hz hz'
      have g3 : OwnSite S (S.reg ld).lab z.site := by
        refine (tour_own' hC.tree ?_).1
        rw [hC.tour]; exact List.mem_append_left _ hz
      exact ⟨x, (hs _ g3).2.2.trans g1, (closedTo_moved hG hM).2 g2⟩
    · rw [show (S'.reg ld).off = (S.reg ld).off by rw [hreg]; rfl]; exact (closedTo_moved hG hM).2 hC.offs
    · unfold ClaimBack
      dsimp only
      rw [hlab, hok]
      refine ⟨hcl, fun i hi => hm i ((h8.mate_iff h.tree i).1 hi), Nat.zero_le _,
        fun _ => ⟨fun g => h.new ((hOwn u).1 g), hF hFF⟩, fun g => absurd rfl g⟩
end

section
/-! ## What a tree shows in round 4 -/

variable {S S₀ S₄ : Snap n D k} {sn : ℕ → Snap n D k} {N T T₀ l r : ℕ} {ld : Fin k} {b u : Fin n} {w : Site k}

/-- **What the tree `l` shows in round 4**: whoever holds a node holds a node of the tree, and every second
home is held. -/
structure Show4 (S S₄ : Snap n D k) (l : ℕ) : Prop where
  own : ∀ i, holder (S₄.reg i) = true → (S₄.reg i).lab = l → Own S l (S₄.pos i)
  second : ∀ i, IsSite S (i, true) → (S.reg i).lab = l →
    holder (S₄.reg i) = true ∧ (S₄.reg i).lab = l ∧ sitePos S (i, true) = some (S₄.pos i)

/-- The same register but for the two records. -/
def Alike (B A : Reg) : Prop := ∃ R R', B = { A with rec0 := R, rec1 := R' }

theorem alike_self (A : Reg) : Alike A A := ⟨A.rec0, A.rec1, rfl⟩

theorem alike_wr {B A : Reg} (h : Alike B A) (d : Bool) (f : NodeRec → NodeRec) : Alike (wr d f B) A := by
  obtain ⟨R, R', rfl⟩ := h
  cases d
  · exact ⟨f R, R', rfl⟩
  · exact ⟨R, f R', rfl⟩

/-- The registers at the beginning, but for the records. -/
theorem show4_mid {X : Fin k → Prop} {B : Fin k → Reg} (hM : Mid S S₄ l X B S.pos T 4)
    (hB : ∀ i, Alike (B i) (S.reg i))
    (hX : ∀ i, X i → ¬ IsSite S (i, true) ∧ (holder (S₄.reg i) = true → (S₄.reg i).lab = l → Own S l (S₄.pos i)))
    (hhome : ∀ i, S.role i = .stl → (S.reg i).here = 1 ∧ (S.reg i).plen ≤ 3 ∧ (S.reg i).walk = false)
    (hpaths : ∀ i, IsSite S (i, true) →
      ∃ u, sitePos S (i, true) = some u ∧ pathEnd S u (backs (S.reg i)) = some (S.pos i)) : Show4 S S₄ l := by
  have hk : ∀ i, (B i).role = (S.reg i).role ∧ (B i).lab = (S.reg i).lab ∧ (B i).two = (S.reg i).two ∧
      (B i).walk = (S.reg i).walk := by
    intro i; obtain ⟨R, R', e⟩ := hB i
    rw [e]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hp4 : ∀ i, midPos S (B i) (S.pos i) 4 = midPos S (S.reg i) (S.pos i) 4 := by
    intro i; obtain ⟨R, R', e⟩ := hB i
    rw [show B i = wr true (fun _ => R') (wr false (fun _ => R) (S.reg i)) from e, midPos_wr, midPos_wr]
  have hpos : ∀ i, S.role i = .stl → sitePos S (i, (S.reg i).two) = some (midPos S (S.reg i) (S.pos i) 4) := by
    intro i hi
    unfold midPos
    cases h4 : (S.reg i).two with
    | false => rfl
    | true =>
      obtain ⟨u, h5, -⟩ := hpaths i ⟨hi, fun _ => h4⟩
      rw [h5, (tripPos_out (hhome i hi).2.1 h5).1]; rfl
  refine ⟨fun i h1 h2 => ?_, fun i hi hl => ?_⟩
  · by_cases hXi : X i
    · exact (hX i hXi).2 h1 h2
    have h3 : S₄.role i = .stl := holder_role h1
    obtain ⟨g1, g2⟩ := hM.of_stl i hXi h3 h2
    obtain ⟨k1, k2, k3, k4⟩ := hk i
    have g3 : S.role i = .stl := k1.symm.trans g1
    refine ⟨(i, (S.reg i).two), ⟨⟨g3, id⟩, k2.symm.trans g2⟩, ?_⟩
    rw [hpos i g3, (hM.stl i hXi g1 g2).2, hp4]
  · have hXi : ¬ X i := fun g => (hX i g).1 hi
    obtain ⟨k1, k2, k3, k4⟩ := hk i
    obtain ⟨g1, g2⟩ := hM.stl i hXi (k1.trans hi.1) (k2.trans hl)
    have h2 : (S.reg i).two = true := hi.2 rfl
    refine ⟨?_, by rw [g1]; exact k2.trans hl, ?_⟩
    · have h3 : (S.reg i).role = .stl := hi.1
      rw [g1]; unfold holder midReg hereAt
      simp [k1, k3, k4, h3, h2, (hhome i hi.1).2.2]
    · have := hpos i hi.1
      rw [h2] at this
      rw [this, g2, hp4]

theorem show4_of (h : Mid4 S S₄ l T)
    (hhome : ∀ i, S.role i = .stl → (S.reg i).here = 1 ∧ (S.reg i).plen ≤ 3 ∧ (S.reg i).walk = false)
    (hpaths : ∀ i, IsSite S (i, true) →
      ∃ u, sitePos S (i, true) = some u ∧ pathEnd S u (backs (S.reg i)) = some (S.pos i)) : Show4 S S₄ l := by
  obtain ⟨X, hM, hX⟩ := h
  exact show4_mid hM (fun i => alike_self _)
    (fun i hi => ⟨(hX i hi).1, fun g _ => (hX i hi).2 g⟩) hhome hpaths

/-- `Guests` and `Hosts` for one tree, from what the other trees show. -/
theorem guests_show (h : ∀ l', l' ≠ l → Show4 S S₄ l') : Guests S S₄ l ∧ Hosts S S₄ l := by
  constructor
  · intro i h1 h2
    obtain ⟨x, h3, h4⟩ := (h _ h2).own i h1 rfl
    exact ⟨x, h3.1, by rw [h3.2]; exact h2, h4⟩
  · intro i h1 h2
    exact (h _ h2).second i h1 rfl

/-- **A node is held in round 0 or in round 4 if and only if it is a node of some tree.** -/
theorem held_sites (h : ∀ l, Show4 S S₄ l)
    (hhome : ∀ i, S.role i = .stl → (S.reg i).here = 1 ∧ (S.reg i).plen ≤ 3 ∧ (S.reg i).walk = false) (v : Fin n) :
    (Held S v ∨ Held S₄ v) ↔ ∃ x, IsSite S x ∧ sitePos S x = some v := by
  constructor
  · rintro (⟨i, h1, h2⟩ | ⟨i, h1, h2⟩)
    · exact ⟨(i, false), ⟨holder_role h1, fun g => by cases g⟩, by rw [← h2]; rfl⟩
    · obtain ⟨x, h3, h4⟩ := (h _).own i h1 rfl
      exact ⟨x, h3.1, h4.trans (congrArg some h2)⟩
  · rintro ⟨⟨i, c⟩, h1, h2⟩
    cases c with
    | false =>
      left
      have h3 : (S.reg i).role = .stl := h1.1
      refine ⟨i, ?_, Option.some.inj h2⟩
      unfold holder; simp [h3, (hhome i h1.1).1, (hhome i h1.1).2.2]
    | true =>
      right
      obtain ⟨g1, -, g3⟩ := (h _).second i h1 rfl
      exact ⟨i, g1, Option.some.inj (g3.symm.trans h2)⟩

/-- A leader that has given a command of this file and repeats it. -/
structure Loud (Z L : Reg) (l T₀ : ℕ) : Prop where
  role : Z.role = .lead
  lab : Z.lab = l
  id : Z.id = L.id
  cmds : Says Z
  take : Z.cmd ≠ .take
  stay : ∀ r co deg rv, 0 < r → r < 4 → leader deg rv { Z with T := T₀ + r } co r = ({ Z with T := T₀ + r }, none)

/-- **The rounds 0 to 3 of a tree whose leader writes a record.** -/
theorem loud_show (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ l ld b)
    (h1 : ∀ co, CoOf (sn 0) ld co → ∃ Z, Loud Z ((sn 0).reg ld) l T₀ ∧
      leader ((sn 0).G.degree b) (revN ((sn 0).G.rev b)) { (sn 0).reg ld with T := T₀ } co 0 = ({ Z with T := T₀ }, none)) : Show4 (sn 0) (sn 4) l := by
  classical
  have a1 := hsn.lo
  have a2 := hsn.hi
  have a3 := hsn.div
  have hcmd := (h.rest ld (by rw [h.lead]; decide)).2.2.2.2
  have key : ∀ r, 0 < r → r ≤ 4 → ∃ Z B, Loud Z ((sn 0).reg ld) l T₀ ∧
      St (sn 0) (sn r) l ld B (sn 0).pos b (T₀ + r) r Z ∧ Cast N l (· = ld) B ∧
      ∀ i, Alike (B i) ((sn 0).reg i) := by
    intro r
    induction r with
    | zero => exact fun g => absurd g (lt_irrefl 0)
    | succ r ih =>
      intro _ hr
      by_cases h0 : r = 0
      · subst h0
        have key : ∃ Z, Loud Z ((sn 0).reg ld) l T₀ ∧ (sn 1).reg ld = { Z with T := T₀ + 1 } ∧ (sn 1).pos ld = b := by
          obtain ⟨co, hco, hreg, hpos⟩ := (hsn.round 0 (by omega)).step ld
          obtain ⟨Z, hZ, g⟩ := h1 co hco
          have hT := (h.rest ld (by rw [h.lead]; decide)).2.1
          have e : { (sn 0).reg ld with T := T₀ } = (sn 0).reg ld := (withT hT).symm
          unfold outOf at hreg hpos
          rw [core_lead ((hsn.goods 0 (by omega) ld).lead h.lead) (by omega) (by omega),
            show (T₀ + 0) % 8 = 0 by omega, ← e, h.pos, g] at hreg hpos
          refine ⟨Z, hZ, ?_, hpos⟩
          rw [hreg]
          change ({ Z with T := T₀ + 1, id := ((sn 0).reg ld).id } : Reg) = _
          rw [← hZ.id]
        obtain ⟨Z, hZ, g1, g2⟩ := key
        refine ⟨Z, (sn 0).reg, hZ, ⟨?_, g1, g2, hZ.lab⟩, h.cast, fun i => alike_self _⟩
        refine mid_step (T := T₀ + 0) (hsn.round 0 (by omega)) (hsn.graph 0 (by omega)) (hsn.goods 0 (by omega))
          (by omega) (by omega) (by omega) (by omega) h.st.mid h.cast ?_
        rintro i rfl _ _
        exact ⟨Or.inl hcmd, fun g => by rw [h.lead] at g; cases g⟩
      · obtain ⟨Z, B, hZ, hS, hC, hB⟩ := ih (by omega) (by omega)
        have hR := hsn.round r (by omega)
        have hg := hsn.goods r (by omega)
        have hr' : (T₀ + r) % 8 = r := by omega
        have hO : Only (sn r) l (· = ld) ld b { Z with T := T₀ + r } :=
          ⟨rfl, hS.reg, hS.pos, hZ.role, hZ.lab, hZ.cmds, fun i g1 g2 => absurd g1 g2, fun g => absurd g hZ.take⟩
        have hm := obey_mid (T := T₀ + r)
          (B' := fun i => if (B i).role = .stl ∧ (B i).lab = l then
            obeyed (midPos (sn 0) (B i) ((sn 0).pos i) r = b) { Z with T := T₀ + r } (B i) r else B i)
          hR (hsn.graph r (by omega)) hg (by omega) (by omega) hr' (by omega) hS.mid hC hO
          (fun i _ g1 g2 => ite_eq_left ⟨g1, g2⟩) (fun i g => ite_eq_right fun g' => g.elim (fun e => e g'.1) fun e => e g'.2)
        refine ⟨Z, _, hZ, ⟨hm.1, ?_, ?_, hZ.lab⟩, hm.2, fun i => ?_⟩
        · obtain ⟨co, hco, hreg, -⟩ := hR.step ld
          have hl : ((sn r).reg ld).role = .lead := by rw [hS.reg]; exact hZ.role
          unfold outOf at hreg
          rw [core_lead ((hg ld).lead hl) (by omega) (by omega), hr', hS.reg, hZ.stay r _ _ _ (by omega) (by omega)] at hreg
          exact hreg
        · obtain ⟨co, hco, -, hpos⟩ := hR.step ld
          have hl : ((sn r).reg ld).role = .lead := by rw [hS.reg]; exact hZ.role
          unfold outOf at hpos
          rw [core_lead ((hg ld).lead hl) (by omega) (by omega), hr', hS.reg, hZ.stay r _ _ _ (by omega) (by omega)] at hpos
          exact hpos.trans hS.pos
        · by_cases c : (B i).role = .stl ∧ (B i).lab = l
          · obtain ⟨d, g, e⟩ := obeyed_same (midPos (sn 0) (B i) ((sn 0).pos i) r = b) { Z with T := T₀ + r } (B i) r
            rw [ite_eq_left c, e]; exact alike_wr (hB i) d g
          · rw [ite_eq_right c]; exact hB i
  obtain ⟨Z, B, hZ, hS, -, hB⟩ := key 4 (by omega) le_rfl
  refine show4_mid hS.mid hB (fun i hi => ?_) (fun i hi => ⟨(h.home i hi).1, (h.home i hi).2.1,
    (h.rest i (by rw [hi]; decide)).2.2.2.1⟩) h.paths
  obtain rfl := hi
  have := mid4_x (l := l) (S := sn 0) (S₄ := sn 4) (i := i) (by rw [h.lead]; decide) (by unfold Snap.role; rw [hS.reg]; change Z.role ≠ _; rw [hZ.role]; decide)
  exact ⟨this.1, fun g _ => this.2 g⟩
end

section
/-! ## The trees whose leader gives a command, in round 4 -/

variable {sn : ℕ → Snap n D k} {N T₀ l r p : ℕ} {ld : Fin k} {b : Fin n} {Z L : Reg}

theorem loud_calm (hN : Z.N = N) (hT : T₀ + 4 < L0 N) (h1 : Z.role = .lead) (h2 : Z.lab = l) (h3 : Z.id = L.id)
    (h4 : Says Z) (h5 : Z.cmd ≠ .take) (hc : Calm Z) : Loud Z L l T₀ :=
  ⟨h1, h2, h3, h4, h5, fun r co deg rv g1 g2 => leader_calm (Y := { Z with T := T₀ + r }) (N := N) (T := T₀ + r)
    hN rfl (by omega) (by omega) g1 ⟨hc.1, hc.2, hc.3, hc.4⟩ (Or.inr (rd_got (Or.inr ⟨by omega, by omega⟩)))⟩

/-- A leader one of whose robots has seen a foreign node. -/
theorem foreign_show (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ ((sn 0).reg ld).lab ld b)
    (hm : ((sn 0).reg ld).mode = .expand) (hL : Free ((sn 0).reg ld)) (hpr : ((sn 0).reg ld).probe = 3)
    (hf : ∃ p, Answer (sn 0) ld (· = 3) p) : Show4 (sn 0) (sn 4) ((sn 0).reg ld).lab := by
  have a2 := hsn.hi
  have hN := (h.rest ld (by rw [h.lead]; decide)).1
  obtain ⟨p, ⟨i, hi, g1, g2, g3⟩, hmin⟩ := answer_least hf
  refine loud_show hsn h fun co hco => ?_
  have hdec : ∀ deg rv, leader deg rv { (sn 0).reg ld with T := T₀ } co 0 =
      (expTail { doorReg ((sn 0).reg ld) p with T := T₀ } co 0, none) := by
    intro deg rv
    rw [leader_expand (T := T₀) (by exact hN) rfl (by omega) (by exact hm) (by decide)
      (by change ((sn 0).reg ld).probe ≠ 2; omega) (by exact hL.claim), expandStep_eq,
      ite_eq_right (by simp), ite_eq_left (by simp [hpr]), decide_door (p := p)]
    · rfl
    · exact (asked_answer (q := (· = 3)) h hco).2 ⟨i, hi, g1, g2, g3⟩
    · intro c x q1 q2 q3 q4
      exact hmin x ((asked_answer (q := (· = 3)) h hco).1 ⟨c, q1, q2, q3, q4⟩)
  have hgA : Gives (doorRec ((sn 0).reg ld).vf p) { doorReg ((sn 0).reg ld) p with got := true } := ⟨Or.inr rfl, rfl⟩
  obtain ⟨⟨k1, k2, k3, -, k5⟩, k6, k7, k8, k9⟩ := event_kept { doorReg ((sn 0).reg ld) p with got := true } .meet
  cases hrd : rd { doorReg ((sn 0).reg ld) p with T := T₀ } co 0 with
  | none =>
    refine ⟨doorReg ((sn 0).reg ld) p, loud_calm (N := N) hN (by omega) hL.role rfl rfl (Or.inr (Or.inr (Or.inr rfl)))
      (by change Cmd.door ≠ Cmd.take; decide) ⟨Nat.zero_le _, fun g => (by cases g), Or.inl hL.claim, Or.inl hm⟩, ?_⟩
    rw [hdec]
    refine Prod.ext ?_ rfl
    unfold expTail
    rw [ite_eq_right (by simp [doorReg]), ite_eq_right (by simp [doorReg]), hrd]
  | some c =>
    obtain ⟨u1, u2⟩ := (event_gives hgA .meet).cmds
    refine ⟨event { doorReg ((sn 0).reg ld) p with got := true } .meet, loud_calm (N := N) (k5.trans hN) (by omega)
      (k3.trans hL.role) k2 k1 u1 u2 ⟨by rw [k6]; exact Nat.zero_le _, fun g => (by rw [k6] at g; cases g),
        Or.inl (k7.trans hL.claim), Or.inr k8⟩, ?_⟩
    rw [hdec]
    refine Prod.ext ?_ rfl
    unfold expTail
    rw [ite_eq_right (by simp [doorReg]), ite_eq_right (by simp [doorReg]), hrd]
    dsimp only
    rw [ite_eq_left (by simp [doorReg]), event_T]

/-- A leader that is back from a lost claim. -/
theorem lost_show (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ ((sn 0).reg ld).lab ld b)
    (hm : ((sn 0).reg ld).mode = .expand) (hpr : ((sn 0).reg ld).probe = 0) (hcl : ((sn 0).reg ld).claim = 4)
    (hok : ((sn 0).reg ld).ok = 0) : Show4 (sn 0) (sn 4) ((sn 0).reg ld).lab := by
  have a2 := hsn.hi
  obtain ⟨hN, -, -, -, hcmd⟩ := h.rest ld (by rw [h.lead]; decide)
  obtain ⟨A, hA⟩ : ∃ A : Reg, A = issue { (sn 0).reg ld with got := true, claim := 0 } .door
    ((sn 0).reg ld).vf ((sn 0).reg ld).clp none := ⟨_, rfl⟩
  have hA2 : A.probe = 0 ∧ A.claim = 0 ∧ A.N = N ∧ A.role = .lead ∧ A.id = ((sn 0).reg ld).id ∧
      A.lab = ((sn 0).reg ld).lab ∧ A.cmd = .door := by
    rw [hA]; exact ⟨hpr, rfl, hN, h.lead, rfl, rfl, rfl⟩
  obtain ⟨b1, b2, b3, b5, b6, b7, b8⟩ := hA2
  obtain ⟨⟨k1, k2, k3, -, k5⟩, k6, k7, k8, k9⟩ := event_kept A .meet
  have hg : Gives (recOf A) A := ⟨Or.inr b8, rfl⟩
  obtain ⟨u1, u2⟩ := (event_gives hg .meet).cmds
  refine loud_show hsn h fun co hco => ?_
  cases hrd : rd { (sn 0).reg ld with T := T₀ } co 0 with
  | none =>
    refine ⟨(sn 0).reg ld, loud_calm (N := N) hN (by omega) h.lead rfl rfl (Or.inl hcmd) (by rw [hcmd]; decide)
      ⟨by omega, fun g => by omega, Or.inr hcl, Or.inl hm⟩, ?_⟩
    rw [leader_claim4 (T := T₀) (by exact hN) rfl (by omega) (by exact hm) (by decide) (by exact hpr) (by exact hcl), hrd]
  | some c =>
    refine ⟨event A .meet, loud_calm (N := N) (k5.trans b3) (by omega) (k3.trans b5) (k2.trans b7) (k1.trans b6) u1 u2
      ⟨by rw [k6, b1]; exact Nat.zero_le _, fun g => (by rw [k6, b1] at g; cases g), Or.inl (k7.trans b2), Or.inr k8⟩,
      ?_⟩
    rw [leader_claim4 (T := T₀) (by exact hN) rfl (by omega) (by exact hm) (by decide) (by exact hpr) (by exact hcl), hrd]
    refine Prod.ext ?_ rfl
    change claimBack { (sn 0).reg ld with T := T₀, got := true } = { event A .meet with T := T₀ }
    unfold claimBack
    rw [ite_eq_left (by simp [hok]), hA, event_T]; rfl

/-- A leader that decides to claim a node. -/
theorem decide_show (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ ((sn 0).reg ld).lab ld b)
    (hm : ((sn 0).reg ld).mode = .expand) (hL : Free ((sn 0).reg ld)) (hpr : ((sn 0).reg ld).probe = 3)
    (hres : ∀ i, i = ld ∨ Mate (sn 0) ld i → ((sn 0).reg i).resp ≠ none → ((sn 0).reg i).res ≠ 3)
    (hg : ∃ p, Answer (sn 0) ld (· ≤ 1) p) : Show4 (sn 0) (sn 4) ((sn 0).reg ld).lab := by
  have a2 := hsn.hi
  have hN := (h.rest ld (by rw [h.lead]; decide)).1
  obtain ⟨p, ⟨i, hi, g1, g2, g3⟩, hmin⟩ := answer_least hg
  refine loud_show hsn h fun co hco => ?_
  have key : ∀ deg rv, leader deg rv { (sn 0).reg ld with T := T₀ } co 0 =
      ({ goReg ((sn 0).reg ld) p (rv p) with T := T₀ }, none) := by
    intro deg rv
    rw [leader_expand (T := T₀) (by exact hN) rfl (by omega) (by exact hm) (by decide)
      (by change ((sn 0).reg ld).probe ≠ 2; omega) (by exact hL.claim), expandStep_eq,
      ite_eq_right (by simp), ite_eq_left (by simp [hpr]), decide_go (p := p)]
    · unfold expTail
      rw [ite_eq_left (by simp [goReg])]; rfl
    · intro c q1 q2 q3
      rcases (asked_iff h hco c).1 q1 with rfl | ⟨m, q4, rfl⟩
      · exact hres ld (Or.inl rfl) q2 q3
      · exact hres m (Or.inr q4) q2 q3
    · exact (asked_answer (q := (· ≤ 1)) h hco).2 ⟨i, hi, g1, g2, g3⟩
    · intro c x q1 q2 q3 q4
      exact hmin x ((asked_answer (q := (· ≤ 1)) h hco).1 ⟨c, q1, q2, q3, q4⟩)
  exact ⟨goReg ((sn 0).reg ld) p (revN ((sn 0).G.rev b) p), ⟨hL.role, rfl, rfl, Or.inr (Or.inr (Or.inl rfl)),
    by change Cmd.setf ≠ Cmd.take; decide, fun r co deg rv g1 g2 =>
      leader_go (Y := { goReg ((sn 0).reg ld) p (revN ((sn 0).G.rev b) p) with T := T₀ + r }) (N := N) (T := T₀ + r)
        hN rfl (by omega) hm (by omega) rfl rfl rfl⟩, key _ _⟩
end

section
open MobilityMatters.Survey.Dispersion.SyncLinearCover (WaitOk Covers TreeStep growInv_tree cover_next waitOk_slot
  slotRun_run)

/-! ## The joint step for all modes -/

section
variable {S : Snap n D k} {N T j : ℕ} {ld : Fin k}

/-- What `LeadInv` says about a leader in EXPAND that is not treated by `PlainExpand`. -/
theorem expand_cases (hA : TreeAt S N T (S.reg ld).lab ld) (hcar : (S.reg ld).carry = true)
    (hok : (S.reg ld).claim = 0 → (S.reg ld).ok = 0) (hO : StepOk S) (hI : LeadInv S N j ld)
    (hmode : (S.reg ld).mode = .expand) :
    PlainExpand S ld ∨
    (∃ b w r τ pre v post, TreeOk S N T (S.reg ld).lab ld b ∧ Exp S (S.reg ld) b w r τ pre v post ∧ Free (S.reg ld) ∧
      (S.reg ld).probe = 3 ∧ (S.reg ld).added < (S.reg ld).quota ∧ (S.reg ld).t < (S.reg ld).s ∧ (S.reg ld).s < 2 * N ∧
      v.came = none ∧ (S.reg ld).off < S.G.degree b ∧ ClosedTo S (S.reg ld).lab b (S.reg ld).off ∧ ProbeInv S ld b w ∧
      ((∃ p, Answer S ld (· = 3) p) ∨ ((¬ ∃ p, Answer S ld (· = 3) p) ∧ (∃ p, Answer S ld (· ≤ 1) p) ∧
        ∀ i, i = ld ∨ Mate S ld i → (S.reg i).resp ≠ none → (S.reg i).res ≠ 3))) ∨
    ((S.reg ld).claim = 4 ∧ ∃ b u w r τ v p, TreeOk S N T (S.reg ld).lab ld b ∧ OwnSite S (S.reg ld).lab w ∧
      sitePos S w = some b ∧ TreeInv S (S.reg ld).lab (some (w, (S.reg ld).vf)) False r τ ∧ (S.reg ld).probe = 0 ∧
      (S.reg ld).ok = 0 ∧ (S.reg ld).clp = some p ∧ S.hop b p = some u ∧ Foreign S (S.reg ld).lab u ∧
      τ.sites.length = (S.reg ld).t ∧ crew S (S.reg ld).lab = (S.reg ld).s ∧ (S.reg ld).t < (S.reg ld).s ∧
      (S.reg ld).s < 2 * N ∧ 2 * covered τ ≤ (S.reg ld).t ∧ v ∈ τ.tour ∧ v.site = w ∧ (S.reg ld).dep = v.dep) ∨
    ((S.reg ld).claim = 3 ∧ ∃ b u q w r τ pre v post p, Claims S N T ld b u q ∧ ClaimTree S N ld b u w r τ pre v post p) := by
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
  have hev : ((S.reg ld).ev = .meet) = False := by rw [e1]; simp
  rw [hev] at h4
  have h7 : (S.reg ld).t < (S.reg ld).s ∧ (S.reg ld).s < 2 * N := by
    unfold EventOk at h7; rw [e1] at h7; exact h7
  have hv0 : (S.reg ld).probe ≠ 0 ∨ (S.reg ld).claim ≠ 0 → v.came = none := by
    intro g; by_contra g'; have := e9 g'; omega
  rcases e10 with ⟨p0, c0, -, -⟩ | ⟨off, sc, clo, ⟨c0, hP⟩ | ⟨p0, p, u, g1, g2, g3, g4, g | g⟩⟩
  · exact Or.inl ⟨hmode, Or.inl ⟨c0, fun g => by omega⟩⟩
  · by_cases p3 : (S.reg ld).probe = 3
    · by_cases hall : ∀ i, i = ld ∨ Mate S ld i → (S.reg i).resp ≠ none → (S.reg i).res = 2
      · exact Or.inl ⟨hmode, Or.inl ⟨c0, fun _ => hall⟩⟩
      · right; left
        rw [ite_eq_right (by omega)] at h3 h4 h5 h6
        have hrs : Resting S ld b := by
          intro i hi
          rcases hP.2.2.2.2 i (Or.inr hi) with ⟨-, q2, q3⟩ | ⟨p, u, -, -, -, -, -, q2, -, q3⟩
          · exact ⟨q3, by omega, hP.2.2.1 i hi⟩
          · exact ⟨(q3 p3).1, by omega, hP.2.2.1 i hi⟩
        have hans : ∀ i, i = ld ∨ Mate S ld i → (S.reg i).resp ≠ none → ∃ p, (S.reg i).resp = some p ∧
            (S.reg i).probe = 3 ∧ ((S.reg i).res = 2 ∨ (S.reg i).res = 3 ∨ (S.reg i).res ≤ 1) := by
          intro i hi q
          rcases hP.2.2.2.2 i hi with ⟨q1, -⟩ | ⟨p, u, q1, -, -, -, -, q2, -, q3⟩
          · exact absurd q1 q
          · exact ⟨p, q1, q2.trans p3, by have := (q3 p3).2; tauto⟩
        refine ⟨b, w, r, τ, pre, v, post, hA.ok h3 hrs, ⟨h1, h2, h4, h5, h6, hmode, e1, e2, e3, e5, e6, e7.1, e7.2.1, e8⟩,
          ⟨hA.lead, hcar, hcmd, htr, hok c0, hmv, c0⟩, p3, e4, h7.1, h7.2, hv0 (by omega), off, clo, hP, ?_⟩
        by_cases hf : ∃ p, Answer S ld (· = 3) p
        · exact Or.inl hf
        · have hne : ∀ i, i = ld ∨ Mate S ld i → (S.reg i).resp ≠ none → (S.reg i).res ≠ 3 := by
            intro i hi q1 q2
            obtain ⟨p, q3, q4, -⟩ := hans i hi q1
            exact hf ⟨p, i, hi, q4, q2, q3⟩
          refine Or.inr ⟨hf, ?_, hne⟩
          push Not at hall
          obtain ⟨i, hi, q1, q2⟩ := hall
          obtain ⟨p, q3, q4, q5⟩ := hans i hi q1
          exact ⟨p, i, hi, q4, by have := hne i hi q1; change (S.reg i).res ≤ 1; omega, q3⟩
    · exact Or.inl ⟨hmode, Or.inl ⟨c0, fun g => absurd g p3⟩⟩
  · right; right; right
    obtain ⟨c3, o0, q1, q2, q3, q4⟩ := g
    rw [ite_eq_left (Or.inr c3)] at h3
    rw [ite_eq_left (Or.inl c3)] at h4
    rw [ite_eq_right (by omega)] at h5 h6
    obtain ⟨q, h3, h3'⟩ := h3
    rw [q1] at h3'
    have hbo : Own S (S.reg ld).lab b := ⟨w, h1, h2⟩
    have hbu : b ≠ u := fun e => q2 (e ▸ hbo)
    refine ⟨c3, b, u, q, w, r, τ, pre, v, post, p, ⟨hA, c3, o0, p0, hmode, sc, hO.dmv hA.lead hgot, h3, q1, h3', q2, hbu,
      q3, fun i hi hp => ?_, fun i i' hi hi' hp hp' => ?_, fun g => ?_, fun i hi hp => ?_⟩,
      ⟨h1, h2, h4, h5, h6, e1, e2, e3, e4, h7.1, h7.2, e5, e6, e7.1, e7.2.1, hv0 (by omega), e8, off, clo, g2, g1, g3, g4⟩⟩
    · obtain ⟨i₀, -, a2, -, a4⟩ := q4 ⟨i, hi⟩
      exact a4 i hi fun e => hp (e ▸ a2)
    · obtain ⟨i₀, -, -, -, a4⟩ := q4 ⟨i, hi⟩
      have key : ∀ i, Mate S ld i → S.pos i = u → i = i₀ := by
        intro i hi hp; by_contra e; exact hbu ((a4 i hi e).1.symm.trans hp)
      exact (key i hi hp).trans (key i' hi' hp').symm
    · obtain ⟨i₀, a1, a2, -⟩ := q4 g; exact ⟨i₀, a1, a2⟩
    · obtain ⟨i₀, -, -, a3, a4⟩ := q4 ⟨i, hi⟩
      by_cases e : i = i₀
      · rw [e]; exact a3
      · exact absurd ((a4 i hi e).1.symm.trans hp) hbu
  · obtain ⟨c4, hrs, -, q1, -⟩ := g
    by_cases o0 : (S.reg ld).ok = 0
    · right; right; left
      rw [ite_eq_right (by omega)] at h3
      rw [ite_eq_left (Or.inr ⟨c4, o0⟩)] at h4
      rw [ite_eq_right (by omega)] at h5 h6
      exact ⟨c4, b, u, w, r, τ, v, p, hA.ok h3 hrs, h1, h2, h4, p0, o0, g1, g4, (q1 o0).2, h5, h6, h7.1, h7.2, by omega,
        by rw [e5]; simp, e6, e7.1⟩
    · exact Or.inl ⟨hmode, Or.inr ⟨c4, o0⟩⟩
end

section
variable {S₀ : Snap n D k} {sn : ℕ → Snap n D k} {N j l : ℕ} {ld : Fin k}

theorem mode_cases (h : LeadInv (sn 0) N j ld) (hm : ((sn 0).reg ld).mode ≠ .expand) :
    Light (sn 0) j ld ∨ Covers (sn 0) j ld := by
  unfold LeadInv at h
  dsimp only at h
  obtain ⟨b, w, r, τ, -, -, -, -, -, -, -, h8⟩ := h
  unfold Light SyncLinearCover.Covers
  cases hmd : ((sn 0).reg ld).mode <;> rw [hmd] at h8 hm <;> simp at h8 hm ⊢
  all_goals omega

theorem growInv_calm0 (h : GrowInv S₀ (sn 0) N j) (hO : StepOk (sn 0)) : Calm0 (sn 0) :=
  ⟨fun i hi => (h.rest i (by rw [hi]; decide)).2.2.2.2.2.2.1, fun i hi => (h.rest i (by rw [hi]; decide)).2.2.2.2.2.2.2, hO⟩

theorem growInv_home (h : GrowInv S₀ (sn 0) N j) (i : Fin k) (hi : (sn 0).role i = .stl) :
    ((sn 0).reg i).here = 1 ∧ ((sn 0).reg i).plen ≤ 3 ∧ ((sn 0).reg i).walk = false :=
  ⟨(h.home i hi).1, (h.home i hi).2.1, (h.rest i (by rw [hi]; decide)).2.2.2.1⟩

/-- **What every tree shows in round 4**, whatever its leader does in this slot. -/
theorem all_show (hsn : SlotRun sn N (G0 N + 8 * j)) (h : GrowInv S₀ (sn 0) N j) (hW : WaitOk (sn 0))
    (hO : StepOk (sn 0)) (hP : ∀ i, PhaseReg N (G0 N) (S₀.reg i))
    (hid : ∀ i i', ((sn 0).reg i).id = ((sn 0).reg i').id → i = i') (l : ℕ) : Show4 (sn 0) (sn 4) l := by
  have hhome := growInv_home h
  have hmid : (∀ ld, (sn 0).role ld = .lead → ((sn 0).reg ld).lab = l →
      Light (sn 0) j ld ∨ Covers (sn 0) j ld ∨ PlainExpand (sn 0) ld) → Show4 (sn 0) (sn 4) l :=
    fun g => show4_of (growInv_mid4 hsn h hP hid hW g) hhome h.paths
  by_cases hl : ∃ ld, (sn 0).role ld = .lead ∧ ((sn 0).reg ld).lab = l
  · obtain ⟨ld, h1, rfl⟩ := hl
    have huniq : ∀ i, (sn 0).role i = .lead → ((sn 0).reg i).lab = ((sn 0).reg ld).lab → i = ld :=
      fun i g1 g2 => growInv_only h g1 h1 g2
    by_cases hm : ((sn 0).reg ld).mode = .expand
    · have hA := growInv_treeAt h hid h1
      rcases expand_cases hA (growInv_carry h h1 (Or.inl (by rw [hm]; decide))) (h.answer ld h1) hO (h.lead ld h1) hm with
        g | ⟨b, w, r, τ, pre, v, post, hT, hE, hL, p3, -, -, -, -, -, -, -, g⟩ |
        ⟨c4, b, u, w, r, τ, v, p, hT, -, -, -, p0, o0, -⟩ | ⟨-, b, u, q, w, r, τ, pre, v, post, p, hC, -⟩
      · exact hmid fun i g1 g2 => by rw [huniq i g1 g2]; exact Or.inr (Or.inr g)
      · rcases g with g | ⟨-, g1, g2⟩
        · exact foreign_show hsn hT hm hL p3 g
        · exact decide_show hsn hT hm hL p3 g2 g1
      · exact lost_show hsn hT hm p0 c4 o0
      · have s4 := claim_four hsn hC
        refine show4_mid s4.mid (fun i => alike_self _) (fun i hi => ?_) hhome h.paths
        have hr : (sn 0).role i ≠ .stl ∧ (sn 4).role i ≠ .stl := by
          rcases hi with rfl | ⟨g1, g2⟩
          · unfold Snap.role; rw [s4.reg]
            refine ⟨by have : ((sn 0).reg i).role = .lead := h1
                       rw [this]; decide, ?_⟩
            change ((sn 0).reg i).role ≠ .stl
            have : ((sn 0).reg i).role = .lead := h1
            rw [this]; decide
          · have g3 := ((mate_def hA i).1 g1).1
            unfold Snap.role; rw [(s4.mate i g1 g2).1]
            have : ((sn 0).reg i).role = .free := g3
            exact ⟨by rw [this]; decide, by change ((sn 0).reg i).role ≠ .stl; rw [this]; decide⟩
        have := mid4_x (l := ((sn 0).reg ld).lab) hr.1 hr.2
        exact ⟨this.1, fun g _ => this.2 g⟩
    · rcases mode_cases (h.lead ld h1) hm with g | g
      · exact hmid fun i g1 g2 => by rw [huniq i g1 g2]; exact Or.inl g
      · exact hmid fun i g1 g2 => by rw [huniq i g1 g2]; exact Or.inr (Or.inl g)
  · exact hmid fun ld g1 g2 => absurd ⟨ld, g1, g2⟩ hl

/-- **The step of a tree whose leader is not away with a claim**, among trees that do anything. -/
theorem other_step (hsn : SlotRun sn N (G0 N + 8 * j)) (h : GrowInv S₀ (sn 0) N j) (hW : WaitOk (sn 0))
    (hO : StepOk (sn 0)) (hP : ∀ i, PhaseReg N (G0 N) (S₀.reg i))
    (hid : ∀ i i', ((sn 0).reg i).id = ((sn 0).reg i').id → i = i')
    (hc : ∀ u v, Relation.ReflTransGen (PortAdj (sn 0).G) u v) (hk : k ≤ n) (hl : (sn 0).role ld = .lead)
    (h3 : ((sn 0).reg ld).claim ≠ 3 ∨ ((sn 0).reg ld).mode ≠ .expand) : TreeStep (sn 0) (sn 8) N (j + 1) ld := by
  have hG := hsn.graph 8 le_rfl
  have hA := growInv_treeAt h hid hl
  by_cases hm : ((sn 0).reg ld).mode = .expand
  · have hcar := growInv_carry h hl (Or.inl (by rw [hm]; decide))
    rcases expand_cases hA hcar (h.answer ld hl) hO (h.lead ld hl) hm with
      g | ⟨b, w, r, τ, pre, v, post, hT, hE, hL, p3, hadd, hlt, hsm, hv, hoff, hcl, hPr, g⟩ |
      ⟨c4, b, u, w, r, τ, v, p, hT, q1, q2, q3, p0, o0, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14⟩ | ⟨g, -⟩
    · have hGH := guests_show (l := ((sn 0).reg ld).lab) fun l' _ => all_show hsn h hW hO hP hid l'
      exact treeStep_at hA hG (expand_next hsn hA hcar (h.answer ld hl) hc hk (h.lead ld hl) g (fun _ => hGH.1) fun _ => hGH.2)
    · rcases g with g | ⟨g, g1, -⟩
      · exact foreign_next hsn hT hE hL p3 hlt hsm hPr g
      · exact claim_next hsn hT hE hL p3 (hO.dmv hl (hA.rest2 ld (by rw [hl]; decide)).2) hadd hlt hsm hv hoff hcl hPr g g1
    · exact lost_next hsn hT q1 q2 q3 hm hcar p0 c4 o0 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14
    · rcases h3 with h3 | h3
      · exact absurd g h3
      · exact absurd hm h3
  · rcases mode_cases (h.lead ld hl) hm with g | g
    · exact treeStep_at hA hG (light_next hsn h hid hl g)
    · exact cover_next hsn h hW hid hl g

/-- In a tree without a leader no node is new. -/
theorem calm_own (hsn : SlotRun sn N (G0 N + 8 * j)) (h : GrowInv S₀ (sn 0) N j)
    (hP : ∀ i, PhaseReg N (G0 N) (S₀.reg i)) (hl : ∀ i, (sn 0).role i = .lead → ((sn 0).reg i).lab ≠ l) {v : Fin n}
    (hv : Own (sn 8) l v) : Own (sn 0) l v := by
  have hc := calm_slot hsn (growInv_calmOk h hP hl)
  have hM : Moved (sn 0) (sn 8) l id := by
    refine moved_id (hsn.graph 8 le_rfl) fun i hi => ?_
    obtain ⟨-, g1, g2⟩ := hc i (hi.imp (fun g => ⟨by rw [g.1]; decide, g.2⟩) fun g => ⟨by rw [g.1]; decide, g.2⟩)
    exact ⟨_, g1, g2⟩
  exact (hM.own_iff v).1 hv

/-- A leader that is away with a claim: its team and its tree. -/
theorem claims_all (h : GrowInv S₀ (sn 0) N j) (hO : StepOk (sn 0))
    (hid : ∀ i i', ((sn 0).reg i).id = ((sn 0).reg i').id → i = i') {m : Fin k} (hm : (sn 0).role m = .lead)
    (h3 : ((sn 0).reg m).claim = 3) (he : ((sn 0).reg m).mode = .expand) :
    ∃ b u q w r τ pre v post p, Claims (sn 0) N (G0 N + 8 * j) m b u q ∧ ClaimTree (sn 0) N m b u w r τ pre v post p := by
  have hA := growInv_treeAt h hid hm
  rcases expand_cases hA (growInv_carry h hm (Or.inl (by rw [he]; decide))) (h.answer m hm) hO (h.lead m hm) he with
    g | ⟨b, w, r, τ, pre, v, post, -, -, hL, -⟩ | ⟨c4, -⟩ | ⟨-, g⟩
  · rcases g.2 with g | g <;> omega
  · have := hL.claim; omega
  · omega
  · exact g

/-- A leader that claims in round 4 is away with a claim since the beginning of the slot. -/
theorem claim_since (hsn : SlotRun sn N (G0 N + 8 * j)) (h : GrowInv S₀ (sn 0) N j) (hO : StepOk (sn 0))
    {m : Fin k} (hm : (sn 4).role m = .lead) (h3 : ((sn 4).reg m).claim = 3) :
    (sn 0).role m = .lead ∧ ((sn 0).reg m).claim = 3 ∧ ((sn 0).reg m).mode = .expand ∧
      ((sn 4).reg m).lab = ((sn 0).reg m).lab := by
  obtain ⟨g1, -, -, g2⟩ := stepOk_rounds hsn hO (growInv_calm0 h hO).got 4 (by omega) m hm
  have g3 := g2 h3
  refine ⟨g1, g3, ?_, ((slot_hist hsn 4 (by omega) m).2.2.1 (by rw [g1]; decide)).2⟩
  by_contra g4
  have hl := h.lead m g1
  have := mode_cases hl g4
  unfold LeadInv at hl
  dsimp only at hl
  obtain ⟨b, w, r, τ, -, -, -, -, -, -, -, h8⟩ := hl
  cases hmd : ((sn 0).reg m).mode <;> rw [hmd] at h8 g4 <;> simp [IdleInv, CoverInv, RetInv, UncoverInv, g3] at h8 g4

/-- **A won node belongs to nobody else at the end of the slot.** -/
theorem won_alone (hsn : SlotRun sn N (G0 N + 8 * j)) (h : GrowInv S₀ (sn 0) N j) (hW : WaitOk (sn 0))
    (hO : StepOk (sn 0)) (hP : ∀ i, PhaseReg N (G0 N) (S₀.reg i))
    (hid : ∀ i i', ((sn 0).reg i).id = ((sn 0).reg i').id → i = i')
    (hc : ∀ u v, Relation.ReflTransGen (PortAdj (sn 0).G) u v) (hk : k ≤ n) {b u : Fin n} {q : ℕ} {y : Fin k}
    (hC : Claims (sn 0) N (G0 N + 8 * j) ld b u q) (hL : ¬ Lost (sn 0) (sn 4) ld)
    (hE : WonEnd (sn 0) (sn 8) N ld b u (G0 N + 8 * j + 8) y) (z : Site k) (hz : IsSite (sn 8) z)
    (hp : sitePos (sn 8) z = some u) : z = (y, false) := by
  have hG := hsn.graph 8 le_rfl
  have hyS : OwnSite (sn 8) ((sn 0).reg ld).lab (y, false) := (hE.sites hC hG _).2 (Or.inr rfl)
  have hyp : sitePos (sn 8) (y, false) = some u := by
    have : sitePos (sn 8) (y, false) = some ((sn 8).pos y) := rfl
    rw [this, hE.npos]
  -- no tree had the node
  have hno : ∀ l, ¬ Own (sn 0) l u := by
    rintro l ⟨x, g1, g2⟩
    rcases (held_sites (fun l => all_show hsn h hW hO hP hid l) (growInv_home h) u).2 ⟨x, g1.1, g2⟩ with g | g
    · exact hL (Or.inl (by rw [hC.pos]; exact g))
    · exact hL (Or.inr (Or.inl (by rw [hC.pos]; exact g)))
  by_cases hlz : ((sn 8).reg z.1).lab = ((sn 0).reg ld).lab
  · rcases (hE.sites hC hG z).1 ⟨hz, hlz⟩ with g | g
    · exact absurd ⟨z, g, (hE.site hG g).2.1.symm.trans hp⟩ (hno _)
    · exact g
  · exfalso
    have hOz : Own (sn 8) ((sn 8).reg z.1).lab u := ⟨z, ⟨hz, rfl⟩, hp⟩
    by_cases hl : ∃ m, (sn 0).role m = .lead ∧ ((sn 0).reg m).lab = ((sn 8).reg z.1).lab
    · obtain ⟨m, g1, g2⟩ := hl
      by_cases h3 : ((sn 0).reg m).claim = 3 ∧ ((sn 0).reg m).mode = .expand
      · obtain ⟨b', u', q', -, -, -, -, -, -, -, hC', -⟩ := claims_all h hO hid g1 h3.1 h3.2
        by_cases hL' : Lost (sn 0) (sn 4) m
        · obtain ⟨g3, -⟩ := lost_end hsn hC' hL'
          have := ((g3.moved hC'.tree hG).own_iff u).1 (by rw [g2]; exact hOz)
          exact hno _ this
        · obtain ⟨y', hE'⟩ := won_end hsn (growInv_calm0 h hO) hC' (fun i i' a1 a2 a3 => (h.neutralApart i a1).2 i' a2 a3) hL'
          rcases (hE'.own hC' hG u).1 (by rw [g2]; exact hOz) with g | g
          · exact hno _ g
          · -- two winners at one node
            have a := claim_four hsn hC
            have a' := claim_four hsn hC'
            have r1 : (sn 4).role ld = .lead := by unfold Snap.role; rw [a.reg]; exact hC.tree.lead
            have r2 : (sn 4).role m = .lead := by unfold Snap.role; rw [a'.reg]; exact hC'.tree.lead
            have c1 : ((sn 4).reg ld).claim = 3 := by rw [a.reg]; exact hC.claim
            have c2 : ((sn 4).reg m).claim = 3 := by rw [a'.reg]; exact hC'.claim
            have l1 : ((sn 4).reg ld).lab = ((sn 0).reg ld).lab := by rw [a.reg]
            have l2 : ((sn 4).reg m).lab = ((sn 0).reg m).lab := by rw [a'.reg]
            rcases lt_trichotomy ((sn 0).reg ld).lab ((sn 0).reg m).lab with e | e | e
            · exact hL' (Or.inr (Or.inr ⟨ld, r1, by rw [a.pos, hC'.pos, g], c1, by rw [l1]; exact e⟩))
            · exact hlz (g2.symm.trans e.symm)
            · exact hL (Or.inr (Or.inr ⟨m, r2, by rw [a'.pos, hC.pos, g], c2, by rw [l2]; exact e⟩))
      · have hs := other_step hsn h hW hO hP hid hc hk g1 (by tauto)
        rcases hs.sites.new z u ⟨hz, g2.symm⟩ hp with g | ⟨g, -⟩
        · exact hno _ g
        · exact hlz (by rw [← g _ hyS.1 hyp]; exact hyS.2)
    · exact hno _ (calm_own hsn h hP (fun i g1 g2 => hl ⟨i, g1, g2⟩) hOz)

/-- **A lost node is a node of another tree at the end of the slot**, if the nodes of the other trees stay. -/
theorem lost_foreign (hsn : SlotRun sn N (G0 N + 8 * j)) (h : GrowInv S₀ (sn 0) N j) (hW : WaitOk (sn 0))
    (hO : StepOk (sn 0)) (hP : ∀ i, PhaseReg N (G0 N) (S₀.reg i))
    (hid : ∀ i i', ((sn 0).reg i).id = ((sn 0).reg i').id → i = i') {b u : Fin n} {q : ℕ}
    (hC : Claims (sn 0) N (G0 N + 8 * j) ld b u q) (hL : Lost (sn 0) (sn 4) ld)
    (hF : ∀ x, Foreign (sn 0) ((sn 0).reg ld).lab x → Foreign (sn 8) ((sn 0).reg ld).lab x) :
    Foreign (sn 8) ((sn 0).reg ld).lab u := by
  classical
  have hG := hsn.graph 8 le_rfl
  have hheld : (Held (sn 0) u ∨ Held (sn 4) u) → Foreign (sn 8) ((sn 0).reg ld).lab u := by
    intro g
    obtain ⟨x, g1, g2⟩ := (held_sites (fun l => all_show hsn h hW hO hP hid l) (growInv_home h) u).1 g
    exact hF u ⟨x, g1, fun e => hC.new ⟨x, ⟨g1, e⟩, g2⟩, g2⟩
  unfold Lost at hL
  rw [hC.pos] at hL
  rcases hL with g | g | ⟨i, g1, g2, g3, g4⟩
  · exact hheld (Or.inl g)
  · exact hheld (Or.inr g)
  · -- the claimant with the least label
    obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => (sn 4).role i = .lead ∧
      (sn 4).pos i = u ∧ ((sn 4).reg i).claim = 3) (fun i => ((sn 4).reg i).lab) ⟨i, by simp [g1, g2, g3]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm hmin
    obtain ⟨m1, m2, m3⟩ := hm
    have hml := hmin i ⟨g1, g2, g3⟩
    obtain ⟨c1, c2, c3, c4⟩ := claim_since hsn h hO m1 m3
    obtain ⟨b', u', q', -, -, -, -, -, -, -, hC', -⟩ := claims_all h hO hid c1 c2 c3
    have hu : u' = u := (claim_four hsn hC').pos.symm.trans m2
    subst hu
    by_cases hL' : Lost (sn 0) (sn 4) m
    · unfold Lost at hL'
      rw [hC'.pos] at hL'
      rcases hL' with g | g | ⟨i', e1, e2, e3, e4⟩
      · exact hheld (Or.inl g)
      · exact hheld (Or.inr g)
      · have := hmin i' ⟨e1, e2, e3⟩; omega
    · obtain ⟨y', hE'⟩ := won_end hsn (growInv_calm0 h hO) hC' (fun i i' a1 a2 a3 => (h.neutralApart i a1).2 i' a2 a3) hL'
      obtain ⟨x, e1, e2⟩ := (hE'.own hC' hG u').2 (Or.inr rfl)
      exact ⟨x, e1.1, by rw [e1.2]; omega, e2⟩

/-- **The step of every tree**, in every mode. -/
theorem every_step (hsn : SlotRun sn N (G0 N + 8 * j)) (h : GrowInv S₀ (sn 0) N j) (hW : WaitOk (sn 0))
    (hO : StepOk (sn 0)) (hP : ∀ i, PhaseReg N (G0 N) (S₀.reg i))
    (hid : ∀ i i', ((sn 0).reg i).id = ((sn 0).reg i').id → i = i')
    (hc : ∀ u v, Relation.ReflTransGen (PortAdj (sn 0).G) u v) (hk : k ≤ n) (hl : (sn 0).role ld = .lead) :
    TreeStep (sn 0) (sn 8) N (j + 1) ld := by
  have hG := hsn.graph 8 le_rfl
  by_cases h3 : ((sn 0).reg ld).claim = 3 ∧ ((sn 0).reg ld).mode = .expand
  · obtain ⟨b, u, q, w, r, τ, pre, v, post, p, hC, hT⟩ := claims_all h hO hid hl h3.1 h3.2
    by_cases hL : Lost (sn 0) (sn 4) ld
    · obtain ⟨g1, g2, g3, g4⟩ := lost_end hsn hC hL
      exact lost_step hG hC g1 g2 g3 g4 hT fun hF => lost_foreign hsn h hW hO hP hid hC hL hF
    · obtain ⟨y, hE⟩ := won_end hsn (growInv_calm0 h hO) hC (fun i i' a1 a2 a3 => (h.neutralApart i a1).2 i' a2 a3) hL
      exact won_step hG hC hE hT fun z g1 g2 => won_alone hsn h hW hO hP hid hc hk hC hL hE z g1 g2
  · exact other_step hsn h hW hO hP hid hc hk hl (by tauto)

/-- **The joint induction step of phase G, for all modes.** -/
theorem growInv_next (hsn : SlotRun sn N (G0 N + 8 * j)) (h : GrowInv S₀ (sn 0) N j) (hW : WaitOk (sn 0))
    (hO : StepOk (sn 0)) (hP : ∀ i, PhaseReg N (G0 N) (S₀.reg i))
    (hid : ∀ i i', ((sn 0).reg i).id = ((sn 0).reg i').id → i = i')
    (hc : ∀ u v, Relation.ReflTransGen (PortAdj (sn 0).G) u v) (hk : k ≤ n) :
    GrowInv S₀ (sn 8) N (j + 1) ∧ WaitOk (sn 8) ∧ StepOk (sn 8) :=
  ⟨growInv_tree hsn h hP fun _ hl => every_step hsn h hW hO hP hid hc hk hl, waitOk_slot hsn hW 8 le_rfl,
    stepOk_slot hsn hO (growInv_calm0 h hO).got⟩

/-- **The same in a run**: the induction step of `GrowInvOk`. -/
theorem growInv_next_run (R : Run n D k) (hs : Sync R) (s j : ℕ)
    (hU : Unified (snap R (start s)) (snap R (slotT s 0)) (2 ^ s)) (hj : j + 1 < growSlots s)
    (h : GrowInv (snap R (slotT s 0)) (snap R (slotT s j)) (2 ^ s) j) (hW : WaitOk (snap R (slotT s j)))
    (hO : StepOk (snap R (slotT s j))) :
    GrowInv (snap R (slotT s 0)) (snap R (slotT s (j + 1))) (2 ^ s) (j + 1) ∧
      WaitOk (snap R (slotT s (j + 1))) ∧ StepOk (snap R (slotT s (j + 1))) := by
  obtain ⟨hsn, hid⟩ := slotRun_run R hs s j hU hj h
  have e : slotT s (j + 1) = slotT s j + 8 := by unfold slotT; omega
  rw [e]
  exact growInv_next hsn h hW hO hU.regs hid R.hconn R.hkn

end

end

section
open MobilityMatters.Survey.Dispersion.SyncLinearCover (WaitOk)
open MobilityMatters.Survey.Dispersion.SyncLinearTours (growInv_start coverOk_of_grow uncoverOk_of_grow)

/-! ## The joint invariant at every slot boundary -/

/-- **The joint invariant of phase G holds at every slot boundary before the last one**: the statement
`SyncLinearPhases.GrowInvOk`.  The base case is `SyncLinearTours.growInv_start`. -/
theorem growInvOk : GrowInvOk := by
  intro n D k R hs s hI hU j hj
  have key : ∀ j, j < growSlots s → GrowInv (snap R (slotT s 0)) (snap R (slotT s j)) (2 ^ s) j ∧
      WaitOk (snap R (slotT s j)) ∧ StepOk (snap R (slotT s j)) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨(growInv_start R hs s hI).1, (growInv_start R hs s hI).2, stepOk_start hU.regs⟩
    | succ j ih =>
      intro hj
      obtain ⟨g1, g2, g3⟩ := ih (by omega)
      exact growInv_next_run R hs s j hU hj g1 g2 g3
  exact (key j hj).1

/-- Obligation 3 of `SyncLinearDesign`, without a condition. -/
theorem coverOk : CoverOk := coverOk_of_grow growInvOk

/-- Obligation 5 of `SyncLinearDesign`, without a condition. -/
theorem uncoverOk : UncoverOk := uncoverOk_of_grow growInvOk
end

end MobilityMatters.Survey.Dispersion.SyncLinearClaim
