module

public import MobilityMatters.Techniques.LinearDispersion.SyncLinearTours

@[expose] public section

/-!
# The staged rule of `SyncLinearDesign`: the end of phase G, from `GrowInv` to `Grown` (hub task 7730)

The growth phase (phase G) of the rule `slRule`, **our own completion of [Kshemkalyani2025Almost] §8.1
p. 21 (Theorem 8.1; merging idea p. 20), never the printed algorithm**.  Obligation 6 of
`SyncLinearDesign`, `GrowEndOk`, says that phase G ends in a snapshot with `Grown`.

**Result.**  `GrowEndOk` follows from the joint invariant `GrowInvOk`, proved in `SyncLinearClaim`, and
from `ExpandBy`, which is obligation 4 (`ExpandOk`) with the slot at which a leader settles; `ExpandBy`
is PROVED in `SyncLinearSettle` (`expandBy`), and with it `GrowEndOk` (`growEndOk`) and `ExpandOk`
(`expandOk`).  The invariant
alone is not enough for our argument: at the last slot boundary every leader must have stopped, and
neither `GrowInv` nor the hypothesis `Stopped` of `GrowEndOk` says so (`gap_last`).

## Status

| source | Lean name | hypotheses | status |
|---|---|---|---|
| our completion: a robot at rest, one round, the last round of the phase included | `still_core`, `still_round` | `EndStill` for all robots; `G0 N < T < L0 N`; `still_round`: `Round S S'` | PROVED |
| (1) the last slot: nobody moves, and `norm` makes the registers | `last_slot` | `Sync R`; `0 < j < growSlots s`; `EndStill` for all robots at slot `j` | PROVED |
| at a slot boundary at which all leaders are idle, all robots are at rest | `rest_one`, `still_of_grow` | `GrowInv`; `PhaseReg` at the end of phase U; every leader idle; `still_of_grow`: `0 < j` | PROVED |
| the components of a snapshot whose trees are frozen or given by `TreeInv` | `EndTrees.same_iff`, `EndTrees.mono` | `EndTrees`; `Forest` and `ActiveAt` for every leader at the end of phase U | PROVED |
| (2) `Forest` for such a snapshot, the clause on the roots included | `EndTrees.forest` | the same | PROVED |
| (3) the clause on the roots by itself (the formula of `Snap.RootTop`) | `EndTrees.rootTop` | `EndTrees`; the clause at the end of phase U | PROVED |
| the same in a run | `rootTop_run` | `Sync R`; `Unified`; `GrowInv` at the last slot boundary; every leader idle there; the clause at the end of phase U | PROVED (CONDITIONAL: `GrowInv`, idle leaders) |
| (2) the clause `regs` | `Ended.phase` | `Ended` | PROVED |
| (2) the clause `met` | `Ended.meets` | `Ended`, `Unified` | PROVED |
| (2) `Grown` | `Ended.grown` | `Ended`, `Unified`, `Forest` at the end | PROVED |
| the last slot of a run gives `Ended` | `ended_run` | `Sync R`; `Unified`; `GrowInv` at the last slot boundary; every leader idle there | PROVED (CONDITIONAL: `GrowInv`, idle leaders) |
| obligation 6, `GrowEndOk` | `growEndOk_of_rest` | `GrowInvOk`, `EndRest` | PROVED (CONDITIONAL: `GrowInvOk`, `EndRest`) |
| every leader has stopped at the last slot boundary | `EndRest` | | DEFINED (a statement) |
| the same from the tours | `grow_stops`, `endRest_of_expand` | `grow_stops`: `CoverOk`, `ExpandBy`, `Sync R`, `StageInv`, `Unified`, `GrowInv` at the slots of the phase, the robot leads at slot 0; `endRest_of_expand`: `GrowInvOk`, `ExpandBy` | PROVED (CONDITIONAL: these) |
| obligation 4 with the slot at which the leader settles | `ExpandBy` | | STATED ONLY here; PROVED in `SyncLinearSettle` (`expandBy`) |
| it gives `ExpandOk` | `expandOk_of_by` | `GrowInvOk`, `ExpandBy` | PROVED (CONDITIONAL: `GrowInvOk` (proved in `SyncLinearClaim`), `ExpandBy` (proved in `SyncLinearSettle`)) |
| **obligation 6**, `GrowEndOk` | `growEndOk_of_expand` | `GrowInvOk`, `ExpandBy` | PROVED (CONDITIONAL: `GrowInvOk` (proved in `SyncLinearClaim`), `ExpandBy` (proved in `SyncLinearSettle`)) |
| obligations 3 to 6 together | `phaseG_of_expand` | `GrowInvOk`, `ExpandBy` | PROVED (CONDITIONAL: the same; both proved in `SyncLinearClaim` / `SyncLinearSettle`) |
| `GrowInv` and `WaitOk` at the last slot boundary and `Stopped` at the end do not give `Grown` | `gap_last` | none (snapshots with 2 nodes and 4 robots, `N = 2`; **not a run**) | PROVED (counterexample) |

No survey row follows from this file.

## The gap, and what closes it

In the last round of the phase `norm` sets the mode of *every* leader to `idle` and deletes the second
home of every coverer.  So `Stopped` at the end of the phase says only that the event is `big` or `meet`.
A leader that only begins its UNCOVER tour in the last slot satisfies it, and its tree is then broken
(`gap_last`: `StageInv`, `Unified`, `GrowInv`, `WaitOk` and `Stopped` hold, `Forest` fails).  This does not
refute `GrowEndOk`, which speaks of runs from the initial lights: there the leaders stop long before.

That they do is the count of `SyncLinearDesign.grow_stopped`.  It cannot be used as it stands, because it
also ends in `Stopped`; `grow_stops` repeats it with the slot.  For this `ExpandOk` is slightly too weak: in
its first case the leader has settled *at the end of the phase*, which allows that it still works at the
last slot boundary.  `ExpandBy` says that it has settled within the bound of the tour.  A proof of
`ExpandOk` by slots should give `ExpandBy` directly.

## Which clause of `Grown` comes from where

At the last slot boundary, with all leaders idle; the last slot changes only clocks and scratch fields.

* `forest`: `apart` from `GrowInv.apart` and `neutralApart`; `home` from `Resting`; `ups`, `kids`, `tree`,
  `root`, `top` from `TreeInv` (`shape`, `rootRec`, `oneRoot`, `all`, `nodup`, `plain`), which `lead` gives for a
  tree with a leader and `done` for one whose leader has settled, and from `frozen` and `Unified.forest` for a
  tree that had no leader; `label` from `keep` and `Unified.forest`.
* `regs`: `rest`, `neutral`, and `plain` or `frozen` for the field `minIn`.
* `mono`: `keep`, `ActiveAt.lab`, `frozen`.  `old`: `taken`, `keep`.
* `stopped`: the event `big` with `EventOk` and the number of robots in `LeadInv`, the event `meet` with the
  clause `met`; `Unified.comp` for a tree without a leader.
* `met`: `TreeInv.doors`, `Foreign`, `EventOk`, `labels`.
* `WaitOk` is not needed.

## Proof and computation

All statements for general `n`, `D`, `k` are proofs.  `decide` and `decide +kernel` are used for equations of
finite types and, in `gap_last`, for fixed snapshots and 8 rounds of `core`; that is a proof by evaluation in
the kernel.  Nothing was tested by simulation.

## What is not covered

* `ExpandBy` (and `ExpandOk`) and `GrowEndOk` and `EndRest` without `ExpandBy` are not proved
  here: they are PROVED in `SyncLinearSettle` (`expandBy`, `expandOk`, `growEndOk`).  `CoverOk` and
  `UncoverOk` are proved in `SyncLinearClaim` from `GrowInvOk`, without `ExpandBy`.
* Whether a snapshot like that of `gap_last` occurs in a run.
* Phases U and L (`SyncLinearUnify`, `SyncLinearLink`), and obligation 8, `RegOk` (PROVED in
  `SyncLinearSettle` as `regOk`).
* The printed Theorem 8.1 and its algorithm.

Moved from `Survey/Dispersion/SyncLinearEnd.lean` (hub task 445), names and namespace unchanged: dispersion and
leader election both use it.
-/

set_option linter.unusedSimpArgs false

namespace MobilityMatters.Survey.Dispersion.SyncLinearEnd

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Dispersion.SyncLinearDesign
open MobilityMatters.Survey.Dispersion.SyncLinearPhases
open MobilityMatters.Survey.Dispersion.SyncLinearGrow
open MobilityMatters.Survey.Dispersion.SyncLinearCover
open MobilityMatters.Survey.Dispersion.SyncLinearTours

variable {n D k : ℕ}

/-! ## The last slot of phase G when all leaders have stopped -/

section Last
variable {N T : ℕ} {a : Reg} {co : List Reg} {deg : ℕ} {rv : ℕ → ℕ}

/-- A register of phase G at rest: neutral, or settled on one node, unsettled without a task, or a
leader that has stopped. -/
def EndStill (N T : ℕ) (a : Reg) : Prop :=
  a = neuReg a.id ∨
    (a.role ≠ .neu ∧ a.N = N ∧ a.T = T ∧ a.fresh = false ∧ a.walk = false ∧ a.transit = false ∧
      a.mv = none ∧ a.cmd = .no ∧ (a.role = .stl → a.two = false ∧ a.trip = 0) ∧
      (a.role = .free → a.probe ≠ 2 ∧ a.claim = 0) ∧
      (a.role = .lead → a.mode = .idle ∧ a.probe = 0 ∧ a.claim = 0 ∧ a.carry = true))

/-- What `norm` leaves of a register. -/
def EndSame (a b : Reg) : Prop :=
  b.id = a.id ∧ b.role = a.role ∧ b.lab = a.lab ∧ b.s = a.s ∧ b.t = a.t ∧ b.ev = a.ev ∧ b.rec0 = a.rec0

/-- The register at the end of phase G of a robot at rest. -/
def endNorm (N : ℕ) (a : Reg) : Reg :=
  match a.role with
  | .neu => neuReg a.id
  | .stl => stlReg a.id a.lab N (L0 N) a.rec0
  | .free => freeReg a.id a.lab N (L0 N)
  | .lead => leadReg a.id a.lab N (L0 N) a.s a.t a.ev

theorem endNorm_congr {a b : Reg} (h : EndSame a b) : endNorm N b = endNorm N a := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  unfold endNorm
  rw [h1, h2, h3, h4, h5, h6, h7]

theorem EndStill.walk (h : EndStill N T a) : a.walk = false ∧ a.cmd = .no ∧
    (a.role = .lead → a.probe = 0 ∧ a.claim = 0 ∧ a.mv = none) ∧ (a.role = .stl → a.trip = 0) := by
  rcases h with h | ⟨-, -, -, -, h1, -, h2, h3, h5, -, h6⟩
  · rw [h]; exact ⟨rfl, rfl, fun g => (by cases g), fun g => (by cases g)⟩
  · exact ⟨h1, h3, fun g => ⟨(h6 g).2.1, (h6 g).2.2.1, h2⟩, fun g => (h5 g).2⟩

theorem still_free (h1 : a.transit = false) (h2 : a.probe ≠ 2) 
    (hco : ∀ b ∈ co, EndStill N T b) (r : ℕ) : freeStep deg rv a co r = (a, none) := by
  unfold freeStep
  rw [ite_eq_right (by simp [h1]), ite_eq_right (by simp [h2])]
  have h4 : (if (r == 1) = true then co.find? fun b => b.walk && b.mode == .t2end && b.fini
      else none) = none := by
    split
    · rw [List.find?_eq_none]
      intro b hb h5
      simp [(hco b hb).walk.1] at h5
    · rfl
  rw [h4]
  dsimp only
  split
  · rfl
  · rename_i b hb
    have h5 := List.mem_of_find?_eq_some hb
    have h6 := List.find?_some hb
    obtain ⟨g1, g2, g3, -⟩ := (hco b h5).walk
    simp only [g1, Bool.false_and, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at h6
    obtain ⟨g4, g5, g6⟩ := g3 h6.1
    rw [ite_eq_right (by simp [g1])]
    unfold follow
    simp [g2, g4, g5, g6]

/-- **One round of a robot at rest**: it stays, and only its clock and the scratch fields change. -/
theorem still_core (h : EndStill N T a) (hco : ∀ b ∈ co, EndStill N T b) (h1 : G0 N < T) (h2 : T < L0 N) :
    (core deg rv a co).2 = none ∧
      (T + 1 < L0 N → EndStill N (T + 1) (core deg rv a co).1 ∧ EndSame a (core deg rv a co).1) ∧
      (T + 1 = L0 N → (core deg rv a co).1 = endNorm N a) := by
  have h0 : ¬ T = 0 := by omega
  rcases h with h | h
  · have e : core deg rv a co = (a, none) := by
      have e1 : core deg rv a co = (neutralStep a co, none) := by rw [h]; rfl
      rw [e1]
      unfold neutralStep
      rw [List.find?_eq_none.2 fun b hb => by simp [(hco b hb).walk.2.1]]
    rw [e]
    refine ⟨rfl, fun _ => ⟨Or.inl h, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ => ?_⟩
    rw [h]; rfl
  · have hh := h
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := h
    have key : ∃ x : Reg, core deg rv a co = (tick x, none) ∧ EndStill N T x ∧ EndSame a x := by
      cases hr : a.role with
      | neu => exact absurd hr c1
      | stl =>
        obtain ⟨g1, g2⟩ := c9 hr
        refine ⟨a, ?_, Or.inr hh, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        have h3 : settler a co (T % 8) = (a, none) := by
          rw [settler_one (N := N) c2 c3 h2 g1 g2 hr]
          · simp [c8]
          · intro b hb
            obtain ⟨q1, q2, -, q4⟩ := (hco b hb).walk
            exact ⟨q1, fun _ _ => Or.inl q2, fun _ g => by rw [q4 g]; decide⟩
        unfold core
        simp only [c4, hr, c3, c5, h0, Bool.false_eq_true, ite_false, reduceCtorEq, beq_iff_eq,
          Bool.false_and, decide_false, beq_eq_false_iff_ne.2 h0, h3]
      | free =>
        refine ⟨a, ?_, Or.inr hh, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        unfold core
        simp only [c4, hr, c3, h0, Bool.false_eq_true, ite_false, reduceCtorEq, beq_iff_eq,
          Bool.false_and, decide_false, beq_eq_false_iff_ne.2 h0, still_free c6 (c10 hr).1 hco]
      | lead =>
        obtain ⟨g1, g2, g4, g3⟩ := c11 hr
        have hw : ∀ r, Waits a r := fun r => ⟨hr, g3, g2, g4, Or.inl g1⟩
        have h3 : leader deg rv a co (T % 8) = (if T % 8 = 7 then endLead a else a, none) := by
          split
          · rename_i g; rw [g, leader_end (hw 7), c7]
          · exact leader_wait c2 c3 h2 (fun _ => by omega) (by omega) (hw _) (Or.inl g1)
        have h4 : EndStill N T (endLead a) ∧ EndSame a (endLead a) := by
          refine ⟨Or.inr ⟨c1, c2, c3, c4, c5, c6, rfl, rfl, c9, c10, c11⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨if T % 8 = 7 then endLead a else a, ?_, ?_⟩
        · unfold core
          simp only [c4, hr, c3, h0, Bool.false_eq_true, ite_false, reduceCtorEq, beq_iff_eq,
            Bool.false_and, decide_false, beq_eq_false_iff_ne.2 h0, h3]
          exact ite_eq_right (by split <;> simp [endLead, hr])
        · split
          · exact h4
          · exact ⟨Or.inr hh, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨x, h3, h4, h5⟩ := key
    rw [h3]
    have hx : x.role ≠ .neu := by rw [h5.2.1]; exact c1
    rcases h4 with h4 | ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11⟩
    · exact absurd (by rw [h4]; rfl) hx
    refine ⟨rfl, fun g => ?_, fun g => ?_⟩
    · dsimp only
      rw [tick_phase d2 d3 (by omega) h2, ite_eq_right (by omega)]
      exact ⟨Or.inr ⟨d1, d2, rfl, d4, d5, d6, d7, d8, d9, d10, d11⟩, h5⟩
    · dsimp only
      rw [tick_phase d2 d3 (by omega) h2, ite_eq_left g, ← endNorm_congr h5]
      unfold SyncLinearDesign.norm endNorm
      dsimp only
      rw [d2, g]
      cases hh : x.role with
      | neu => exact absurd hh hx
      | _ => rfl

/-- One round between snapshots. -/
theorem still_round {S S' : Snap n D k} (hR : Round S S') (h : ∀ i, EndStill N T (S.reg i))
    (h1 : G0 N < T) (h2 : T < L0 N) (i : Fin k) : S'.pos i = S.pos i ∧
      (T + 1 < L0 N → EndStill N (T + 1) (S'.reg i) ∧ EndSame (S.reg i) (S'.reg i)) ∧
      (T + 1 = L0 N → S'.reg i = endNorm N (S.reg i)) := by
  obtain ⟨co, g1, g2, g3⟩ := hR.step i
  have hco : ∀ b ∈ co, EndStill N T b := by
    intro b hb
    obtain ⟨j, -, -, rfl⟩ := g1.mem.1 hb
    exact h j
  obtain ⟨q1, q2, q3⟩ := still_core (deg := S.G.degree (S.pos i)) (rv := revN (S.G.rev (S.pos i))) (h i) hco h1 h2
  unfold outOf at g2 g3
  rw [q1] at g3
  refine ⟨g3, fun g => ?_, fun g => ?_⟩
  · obtain ⟨q4, q5⟩ := q2 g
    have e : S'.reg i = (core (S.G.degree (S.pos i)) (revN (S.G.rev (S.pos i))) (S.reg i) co).1 := by
      rw [g2, ← q5.1]
    rw [e]; exact ⟨q4, q5⟩
  · rw [g2, q3 g]
    unfold endNorm
    split <;> rfl

/-- **The last slot of phase G in a run**: if all robots are at rest, nobody moves, and `norm` makes the
registers of the end of the phase. -/
theorem last_slot (R : Run n D k) (hs : Sync R) (s j : ℕ) (hj : j < growSlots s) (h0 : 0 < j)
    (h : ∀ i, EndStill (2 ^ s) (G0 (2 ^ s) + 8 * j) ((snap R (slotT s j)).reg i)) (i : Fin k) :
    (snap R (slotT s (growSlots s))).pos i = (snap R (slotT s j)).pos i ∧
      (snap R (slotT s (growSlots s))).reg i = endNorm (2 ^ s) ((snap R (slotT s j)).reg i) := by
  have hL : L0 (2 ^ s) = G0 (2 ^ s) + 8 * growSlots s := by unfold L0 growSlots; omega
  have key : ∀ d, G0 (2 ^ s) + 8 * j + d < L0 (2 ^ s) → ∀ i,
      (snap R (slotT s j + d)).pos i = (snap R (slotT s j)).pos i ∧
      EndStill (2 ^ s) (G0 (2 ^ s) + 8 * j + d) ((snap R (slotT s j + d)).reg i) ∧
      EndSame ((snap R (slotT s j)).reg i) ((snap R (slotT s j + d)).reg i) := by
    intro d
    induction d with
    | zero => exact fun _ i => ⟨rfl, h i, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | succ d ih =>
      intro hd i
      have g := ih (by omega)
      obtain ⟨q1, q2, -⟩ := still_round (snap_round R hs (slotT s j + d)) (fun i => (g i).2.1) (by omega) (by omega) i
      obtain ⟨q3, q4⟩ := q2 (by omega)
      obtain ⟨g1, -, a1, a2, a3, a4, a5, a6, a7⟩ := g i
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := q4
      exact ⟨q1.trans g1, q3, b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7⟩
  obtain ⟨d, hd⟩ : ∃ d, 8 * growSlots s = 8 * j + d + 1 := ⟨8 * growSlots s - 8 * j - 1, by omega⟩
  have g := key d (by omega)
  obtain ⟨q1, -, q3⟩ := still_round (snap_round R hs (slotT s j + d)) (fun i => (g i).2.1) (by omega) (by omega) i
  have e : slotT s (growSlots s) = slotT s j + d + 1 := by unfold slotT; omega
  rw [e]
  exact ⟨q1.trans (g i).1, (q3 (by omega)).trans (endNorm_congr (g i).2.2)⟩

end Last

/-! ## All robots are at rest at the last slot boundary -/

section Rest
variable {S₀ S : Snap n D k} {N j : ℕ}

/-- If all leaders have stopped, no robot covers two nodes. -/
theorem rest_one (h : GrowInv S₀ S N j) (hP : ∀ i, PhaseReg N (G0 N) (S₀.reg i))
    (hI : ∀ i, S.role i = .lead → (S.reg i).mode = .idle) (i : Fin k) (hi : S.role i = .stl) :
    (S.reg i).two = false := by
  by_cases ha : Active S₀ (S.reg i).lab
  · by_cases hl : ∃ ld, S.role ld = .lead ∧ (S.reg ld).lab = (S.reg i).lab
    · obtain ⟨ld, h1, h2⟩ := hl
      obtain ⟨g1, g2, -⟩ := leadInv_zero (h.lead ld h1) (Or.inr (Or.inr (hI ld h1)))
      obtain ⟨b, w, r, τ, -, -, -, h4, -, -, -, h8⟩ := leadInv_data (h.lead ld h1) g1 g2
      unfold ModeInv at h8
      rw [hI ld h1] at h8
      by_contra g
      have h5 : ((i, true) : Site k) ∈ τ.sites := (h4.all _).2 ⟨⟨hi, fun _ => by simpa using g⟩, h2.symm⟩
      have h6 : τ.sites.filter (fun x => x.2) = [] := List.length_eq_zero_iff.1 h8.2.2.1
      exact absurd (List.mem_filter.2 ⟨h5, rfl⟩) (by rw [h6]; simp)
    · exact ((h.done _ ha fun ld h1 h2 => hl ⟨ld, h1, h2⟩).1 i (by rw [hi]; decide) rfl).2
  · obtain ⟨g1, -⟩ := h.frozen i (by rw [hi]; decide) ha
    have g2 : (S₀.reg i).role = .stl := by
      have : (S.reg i).role = .stl := hi
      rw [g1] at this; exact this
    rw [g1]; exact (phase_stl (hP i) g2).1

/-- **At a slot boundary at which all leaders have stopped, all robots are at rest.** -/
theorem still_of_grow (h : GrowInv S₀ S N j) (hP : ∀ i, PhaseReg N (G0 N) (S₀.reg i)) (h0 : 0 < j)
    (hI : ∀ i, S.role i = .lead → (S.reg i).mode = .idle) (i : Fin k) :
    EndStill N (G0 N + 8 * j) (S.reg i) := by
  by_cases hn : S.role i = .neu
  · exact Or.inl ((growInv_good h hP i).neu hn)
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, -⟩ := h.rest i hn
    refine Or.inr ⟨hn, a1, a2, a3, a4, a5, a6, a7, ?_⟩
    cases hr : S.role i with
    | neu => exact absurd hr hn
    | stl =>
      have h1 := rest_one h hP hI i hr
      have h2 := (h.home i hr).2.2
      rw [h1] at h2
      have hr : (S.reg i).role = .stl := hr
      exact ⟨fun _ => ⟨h1, h2⟩, fun g => absurd (hr.symm.trans g) (by decide), fun g => absurd (hr.symm.trans g) (by decide)⟩
    | free =>
      have hr' : (S.reg i).role = .free := hr
      have hp : (S.reg i).probe ≠ 2 ∧ (S.reg i).claim = 0 := by
        by_cases hl : ∃ ld, S.role ld = .lead ∧ (S.reg ld).lab = (S.reg i).lab
        · obtain ⟨ld, h1, h2⟩ := hl
          obtain ⟨-, -, g3⟩ := leadInv_zero (h.lead ld h1) (Or.inr (Or.inr (hI ld h1)))
          exact (g3 i (by unfold Mate mate; simp [hr', h2, a5])).2
        · have hC := growInv_calmOk h hP (l := (S.reg i).lab) fun ld h1 h2 => hl ⟨ld, h1, h2⟩
          exact hC.calm i hr rfl
      exact ⟨fun g => absurd (hr'.symm.trans g) (by decide), fun _ => hp, fun g => absurd (hr'.symm.trans g) (by decide)⟩
    | lead =>
      have hr' : (S.reg i).role = .lead := hr
      obtain ⟨g1, g2, -⟩ := leadInv_zero (h.lead i hr) (Or.inr (Or.inr (hI i hr)))
      refine ⟨fun g => absurd (hr'.symm.trans g) (by decide), fun g => absurd (hr'.symm.trans g) (by decide),
        fun _ => ⟨hI i hr, g1, g2, ?_⟩⟩
      rcases h.carry i hr with g | g
      · omega
      · exact g

end Rest

/-! ## Child lists -/

section Lists
open SyncLinearUnify (tops tops_sub)
variable {S : Snap n D k}

/-- Every site of a tree has its own child list in the registers. -/
theorem rep_childs (F : Kids (Site k)) : ∀ y o, Rep S none y o F → F.sites.Nodup → ∀ x ∈ F.sites,
    ∃ a, Rep S none x (siteRec S x).kid a ∧ a.sites.Nodup ∧ ∀ z ∈ a.sites, z ∈ F.sites := by
  induction F with
  | nil => intro y o _ _ x hx; cases hx
  | node c a b iha ihb =>
    rintro y o ⟨p, v, u, h1, h2, h3, h4, h5, h6, h7⟩ hn x hx
    simp only [Kids.sites, List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append] at hn hx ⊢
    obtain ⟨n1, n2, n3, -⟩ := hn
    rcases hx with rfl | hx | hx
    · exact ⟨a, h6, n2, fun z hz => Or.inr (Or.inl hz)⟩
    · obtain ⟨c', g1, g2, g3⟩ := iha _ _ h6 n2 x hx
      exact ⟨c', g1, g2, fun z hz => Or.inr (Or.inl (g3 z hz))⟩
    · obtain ⟨c', g1, g2, g3⟩ := ihb _ _ h7 n3 x hx
      exact ⟨c', g1, g2, fun z hz => Or.inr (Or.inr (g3 z hz))⟩

/-- Every site of a tree is in a child list. -/
theorem rep_parent (F : Kids (Site k)) : ∀ y o, Rep S none y o F → ∀ x ∈ F.sites,
    x ∈ tops F ∨ ∃ z ∈ F.sites, ∃ a, Rep S none z (siteRec S z).kid a ∧ x ∈ tops a ∧
      ∀ z ∈ a.sites, z ∈ F.sites := by
  induction F with
  | nil => intro y o _ x hx; cases hx
  | node c a b iha ihb =>
    rintro y o ⟨p, v, u, h1, h2, h3, h4, h5, h6, h7⟩ x hx
    simp only [Kids.sites, List.mem_cons, List.mem_append, tops] at hx ⊢
    rcases hx with rfl | hx | hx
    · exact Or.inl (Or.inl rfl)
    · rcases iha _ _ h6 x hx with g | ⟨z, g1, c', g2, g3, g4⟩
      · exact Or.inr ⟨c, Or.inl rfl, a, h6, g, fun z hz => Or.inr (Or.inl hz)⟩
      · exact Or.inr ⟨z, Or.inr (Or.inl g1), c', g2, g3, fun z hz => Or.inr (Or.inl (g4 z hz))⟩
    · rcases ihb _ _ h7 x hx with g | ⟨z, g1, c', g2, g3, g4⟩
      · exact Or.inl (Or.inr g)
      · exact Or.inr ⟨z, Or.inr (Or.inr g1), c', g2, g3, fun z hz => Or.inr (Or.inr (g4 z hz))⟩

/-- The pointers of a child list. -/
theorem rep_tops (F : Kids (Site k)) : ∀ y o, Rep S none y o F → ∀ x ∈ tops F,
    ∃ v u p, sitePos S y = some v ∧ S.hop v p = some u ∧ sitePos S x = some u ∧
      (siteRec S x).par = some (revN (S.G.rev v) p) := by
  induction F with
  | nil => intro y o _ x hx; cases hx
  | node c a b _ ihb =>
    rintro y o ⟨p, v, u, h1, h2, h3, h4, h5, h6, h7⟩ x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨v, u, p, h2, h3, h4, h5⟩
    · exact ihb _ _ h7 x hx

/-- A child list of first homes is `Chained`. -/
theorem rep_chained (F : Kids (Site k)) : ∀ y o, Rep S none y o F → (∀ x ∈ tops F, x.2 = false) →
    S.Chained o ((tops F).map fun x => (x.1, true)) := by
  induction F with
  | nil => intro y o h _; exact h
  | node c a b _ ihb =>
    rintro y o ⟨p, v, u, h1, h2, h3, h4, h5, h6, h7⟩ hx
    have hc : c = (c.1, false) := Prod.ext rfl (hx c (List.mem_cons_self))
    refine ⟨?_, ?_⟩
    · rw [hc] at h4 h5
      have e : S.pos c.1 = u := Option.some.inj h4
      change _ = ((S.reg c.1).rec0.par).map _
      rw [show (S.reg c.1).rec0.par = some (revN (S.G.rev v) p) from h5, e, h1, Option.map_some,
        (SyncLinearUnify.hop_rev h3).2]
    · have h8 := ihb y _ h7 fun x hx' => hx x (List.mem_cons_of_mem _ hx')
      rw [hc] at h8; exact h8

end Lists

/-! ## A snapshot whose trees are frozen or given by `TreeInv` -/

/-- **The trees at the end of phase G**, compared with the end `S₀` of phase U: every robot covers one
node; a tree whose label had a leader is given by `TreeInv`, with its other robots at the root; a tree
whose label had none is unchanged. -/
structure EndTrees (S₀ F : Snap n D k) : Prop where
  graph : F.G = S₀.G
  same : ∀ i, (F.reg i).id = (S₀.reg i).id
  ids : ∀ i j, (S₀.reg i).id = (S₀.reg j).id → i = j
  one : ∀ i, F.role i = .stl → (F.reg i).two = false
  apart : ∀ i j, i ≠ j → (F.role i = .stl ∨ F.role i = .neu) → (F.role j = .stl ∨ F.role j = .neu) →
    F.pos i ≠ F.pos j
  keep : ∀ i, S₀.role i ≠ .neu → F.role i ≠ .neu ∧ (F.reg i).lab = (S₀.reg i).lab
  taken : ∀ i, S₀.role i = .neu → F.role i ≠ .neu → Active S₀ (F.reg i).lab
  frozen : ∀ i, F.role i ≠ .neu → ¬ Active S₀ (F.reg i).lab →
    F.role i = S₀.role i ∧ (F.reg i).rec0 = (S₀.reg i).rec0 ∧ F.pos i = S₀.pos i
  tree : ∀ l, Active S₀ l → ∃ r τ d, TreeInv F l none d (r, false) τ ∧
    ∀ i, F.role i ≠ .neu → F.role i ≠ .stl → (F.reg i).lab = l → F.pos i = F.pos r

namespace EndTrees
open SyncLinearUnify (tops tops_sub)
variable {S₀ F : Snap n D k} {N : ℕ}

/-- A labelled robot of a tree without a leader. -/
def Fz (S₀ F : Snap n D k) (i : Fin k) : Prop := F.role i ≠ .neu ∧ ¬ Active S₀ (F.reg i).lab

/-- Robots of one component of `S₀` keep a common label, if it had a leader. -/
theorem lab0 (h : EndTrees S₀ F) (hF : S₀.Forest) (hA : ∀ i, S₀.role i = .lead → ActiveAt S₀ N i) {i j : Fin k}
    (hi : S₀.role i ≠ .neu) (hs : S₀.Same i j) (ha : Active S₀ (S₀.reg i).lab) :
    (S₀.reg j).lab = (S₀.reg i).lab := by
  obtain ⟨ld, h1, h2⟩ := ha
  have h3 := same_of_lab hF h.ids (i := ld) (j := i) (by rw [h1]; decide) hi h2
  rw [(hA ld h1).lab j (h3.trans hs), h2]

theorem fz_old (h : EndTrees S₀ F) {i : Fin k} (hi : Fz S₀ F i) : S₀.role i ≠ .neu :=
  fun g => hi.2 (h.taken i g hi.1)

theorem fz_same (h : EndTrees S₀ F) (hF : S₀.Forest) (hA : ∀ i, S₀.role i = .lead → ActiveAt S₀ N i) {i j : Fin k}
    (hi : Fz S₀ F i) (hs : S₀.Same i j) : Fz S₀ F j := by
  have h1 := h.fz_old hi
  have h2 : S₀.role j ≠ .neu := fun g => h1 ((SyncLinearUnify.same_neu hs.symm (Or.inl g)) ▸ g)
  obtain ⟨g1, g2⟩ := h.keep i h1
  obtain ⟨g3, g4⟩ := h.keep j h2
  refine ⟨g3, fun g => hi.2 ?_⟩
  rw [g4] at g
  rw [g2, h.lab0 hF hA h2 hs.symm g]; exact g

theorem points_fz (h : EndTrees S₀ F) (hF : S₀.Forest) (hA : ∀ i, S₀.role i = .lead → ActiveAt S₀ N i)
    {i j : Fin k} {b : Bool} (hi : Fz S₀ F i) : F.Points i b j ↔ S₀.Points i b j := by
  obtain ⟨a1, a2, a3⟩ := h.frozen i hi.1 hi.2
  have hup : upPort (F.reg i) b = upPort (S₀.reg i) b := by unfold upPort; rw [a2]
  have mp : ∀ {j'}, S₀.Points i b j' → F.Points i b j' := by
    rintro j' ⟨g1, g2, p, g3, g4⟩
    have hj := h.fz_same hF hA hi (.rel _ _ (Or.inl ⟨b, g1, g2, p, g3, g4⟩))
    obtain ⟨b1, b2, b3⟩ := h.frozen j' hj.1 hj.2
    exact ⟨a1.trans g1, b1.trans g2, p, hup.trans g3, by rw [hop_congr h.graph, a3, b3]; exact g4⟩
  refine ⟨?_, mp⟩
  rintro ⟨g1, g2, p, g3, g4⟩
  obtain ⟨j', hj'⟩ := hF.ups i b (a1.symm.trans g1) (by rw [← hup, g3]; simp)
  obtain ⟨-, q2, p', q3, q4⟩ := mp hj'
  rw [g3] at q3; cases q3
  rw [g4] at q4
  by_cases e : j = j'
  · rw [e]; exact hj'
  · exact absurd (Option.some.inj q4) (h.apart j j' e (Or.inl g2) (Or.inl q2))

theorem joined_fz (h : EndTrees S₀ F) (hF : S₀.Forest) (hA : ∀ i, S₀.role i = .lead → ActiveAt S₀ N i)
    {i j : Fin k} (hi : Fz S₀ F i) : F.Joined i j ↔ S₀.Joined i j := by
  obtain ⟨a1, a2, a3⟩ := h.frozen i hi.1 hi.2
  have mp : ∀ {j'}, S₀.Joined i j' → F.Joined i j' := by
    rintro j' (⟨b, g⟩ | ⟨g1, g2, g3⟩)
    · exact Or.inl ⟨b, (h.points_fz hF hA hi).2 g⟩
    · have hj := h.fz_same hF hA hi (.rel _ _ (Or.inr ⟨g1, g2, g3⟩))
      obtain ⟨b1, b2, b3⟩ := h.frozen j' hj.1 hj.2
      exact Or.inr ⟨by rw [a1]; exact g1, b1.trans g2, by rw [a3, b3]; exact g3⟩
  refine ⟨?_, mp⟩
  rintro (⟨b, g⟩ | ⟨g1, g2, g3⟩)
  · exact Or.inl ⟨b, (h.points_fz hF hA hi).1 g⟩
  · obtain ⟨j', q1, q2⟩ := hF.home i (by rw [← a1]; exact g1)
    have q : S₀.Joined i j' := Or.inr ⟨by rw [← a1]; exact g1, q1, q2⟩
    rcases mp q with ⟨b, q3⟩ | ⟨-, q3, q4⟩
    · have := q3.1; rcases g1 with g1 | g1 <;> rw [g1] at this <;> cases this
    · by_cases e : j = j'
      · rw [e]; exact q
      · exact absurd (g3.symm.trans q4) (h.apart j j' e (Or.inl g2) (Or.inl q3))

/-! ### A tree with a label that had a leader -/

theorem own_iff (h : EndTrees S₀ F) {l : ℕ} {x : Site k} :
    OwnSite F l x ↔ x.2 = false ∧ F.role x.1 = .stl ∧ (F.reg x.1).lab = l := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, h1, h3⟩
    by_contra g
    have := h2 (by simpa using g)
    rw [h.one x.1 h1] at this; cases this
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h2, fun g => by rw [h1] at g; cases g⟩, h3⟩

theorem site_apart (h : EndTrees S₀ F) (x y : Site k) (v : Fin n) (hx : IsSite F x) (hy : IsSite F y)
    (h1 : sitePos F x = some v) (h2 : sitePos F y = some v) : x = y := by
  obtain ⟨x1, x2, -⟩ := h.own_iff.1 ⟨hx, rfl⟩
  obtain ⟨y1, y2, -⟩ := h.own_iff.1 ⟨hy, rfl⟩
  obtain ⟨i, c⟩ := x
  obtain ⟨j, c'⟩ := y
  dsimp only at x1 y1 x2 y2; subst x1 y1
  by_cases e : i = j
  · rw [e]
  · exact absurd ((Option.some.inj h1).trans (Option.some.inj h2).symm) (h.apart i j e (Or.inl x2) (Or.inl y2))

variable {l : ℕ} {r : Fin k} {τ : Kids (Site k)} {d : Prop}

/-- The flagged root has no parent; every other node points to a node of the tree. -/
theorem parent_of (h : EndTrees S₀ F) (hT : TreeInv F l none d (r, false) τ) {i : Fin k}
    (h1 : F.role i = .stl) (h2 : (F.reg i).lab = l) (hr : i ≠ r) :
    ∃ v ∈ τ.tour, ∃ w ∈ τ.tour, v.site = (i, false) ∧ v.dep = w.dep + 1 ∧ w.site.2 = false ∧
      (F.reg w.site.1).lab = l ∧ F.Points i true w.site.1 := by
  obtain ⟨v, v1, v2⟩ := tour_all hT (h.own_iff.2 ⟨rfl, h1, h2⟩ : OwnSite F l (i, false))
  have hd : v.dep ≠ 0 := fun g => hr (congrArg Prod.fst (v2.symm.trans (tour_root hT v1 g)))
  obtain ⟨w, w1, w2, p, u, u', w3, w4, w5, w6⟩ := tour_parent hT v1 hd
  obtain ⟨q1, q2, q3⟩ := h.own_iff.1 (tour_own hT w1).1
  have e : w.site = (w.site.1, false) := Prod.ext rfl q1
  rw [v2] at w3 w4
  rw [e] at w5
  refine ⟨v, v1, w, w1, v2, w2, q1, q3, h1, q2, p, w3, ?_⟩
  rw [show F.pos i = u from Option.some.inj w4, w6, ← show F.pos w.site.1 = u' from Option.some.inj w5]

theorem same_root (h : EndTrees S₀ F) (hT : TreeInv F l none d (r, false) τ)
    (hat : ∀ i, F.role i ≠ .neu → F.role i ≠ .stl → (F.reg i).lab = l → F.pos i = F.pos r)
    {i : Fin k} (h1 : F.role i ≠ .neu) (h2 : (F.reg i).lab = l) : F.Same i r := by
  have key : ∀ m, ∀ v ∈ τ.tour, v.dep = m → F.Same v.site.1 r := by
    intro m
    induction m with
    | zero => intro v hv hd; rw [tour_root hT hv hd]; exact Snap.Same.refl r
    | succ m ih =>
      intro v hv hd
      obtain ⟨q1, q2, q3⟩ := h.own_iff.1 (tour_own hT hv).1
      obtain ⟨w, w1, w2, p, u, u', w3, w4, w5, w6⟩ := tour_parent hT hv (by omega)
      obtain ⟨g1, g2, g3⟩ := h.own_iff.1 (tour_own hT w1).1
      refine Snap.Same.trans (.rel _ _ (Or.inl ⟨true, q2, g2, p, ?_, ?_⟩)) (ih w w1 (by omega))
      · rw [show v.site = (v.site.1, false) from Prod.ext rfl q1] at w3; exact w3
      · rw [show v.site = (v.site.1, false) from Prod.ext rfl q1] at w4
        rw [show w.site = (w.site.1, false) from Prod.ext rfl g1] at w5
        rw [show F.pos v.site.1 = u from Option.some.inj w4, w6,
          ← show F.pos w.site.1 = u' from Option.some.inj w5]
  have hrs : F.role r = .stl := by
    obtain ⟨a, ha, -⟩ := hT.shape
    exact (h.own_iff.1 ((hT.all (r, false)).1 (by rw [ha]; simp [Kids.sites]))).2.1
  by_cases hs : F.role i = .stl
  · obtain ⟨v, v1, v2⟩ := tour_all hT (h.own_iff.2 ⟨rfl, hs, h2⟩ : OwnSite F l (i, false))
    have := key _ v v1 rfl
    rw [v2] at this; exact this
  · refine .rel _ _ (Or.inr ⟨?_, hrs, hat i h1 hs h2⟩)
    cases hh : F.role i with
    | neu => exact absurd hh h1
    | stl => exact absurd hh hs
    | free => exact Or.inl rfl
    | lead => exact Or.inr rfl

theorem joined_act (h : EndTrees S₀ F) (hT : TreeInv F l none d (r, false) τ)
    (hat : ∀ i, F.role i ≠ .neu → F.role i ≠ .stl → (F.reg i).lab = l → F.pos i = F.pos r)
    {i j : Fin k} (h2 : (F.reg i).lab = l) (hj : F.Joined i j) :
    F.role i ≠ .neu ∧ F.role j ≠ .neu ∧ (F.reg j).lab = l := by
  rcases hj with ⟨b, g⟩ | ⟨g1, g2, g3⟩
  · obtain ⟨g1, g2, p, g3, g4⟩ := g
    refine ⟨by rw [g1]; decide, by rw [g2]; decide, ?_⟩
    have ho : OwnSite F l (i, false) := h.own_iff.2 ⟨rfl, g1, h2⟩
    cases b with
    | false => have := (hT.plain _ ho).1; rw [show (siteRec F (i, false)).link = some p from g3] at this; cases this
    | true =>
      by_cases e : i = r
      · have := hT.rootRec.2.1
        rw [← e, show (siteRec F (i, false)).par = some p from g3] at this; cases this
      · obtain ⟨v, -, w, -, -, -, -, q1, -, q2, p', q3, q4⟩ := h.parent_of hT g1 h2 e
        rw [g3] at q3; cases q3
        rw [g4] at q4
        by_cases e' : j = w.site.1
        · rw [e']; exact q1
        · exact absurd (Option.some.inj q4) (h.apart _ _ e' (Or.inl g2) (Or.inl q2))
  · have h1 : F.role i ≠ .neu := by rcases g1 with g1 | g1 <;> rw [g1] <;> decide
    refine ⟨h1, by rw [g2]; decide, ?_⟩
    have g4 := hat i h1 (by rcases g1 with g1 | g1 <;> rw [g1] <;> decide) h2
    have hr : OwnSite F l (r, false) := by
      obtain ⟨a, ha, -⟩ := hT.shape
      exact (hT.all (r, false)).1 (by rw [ha]; simp [Kids.sites])
    obtain ⟨-, r1, r2⟩ := h.own_iff.1 hr
    by_cases e : j = r
    · rw [e]; exact r2
    · exact absurd (g3.symm.trans g4) (h.apart _ _ e (Or.inl g2) (Or.inl r1))

/-! ### Components -/

/-- **Components only grow.** -/
theorem mono (h : EndTrees S₀ F) (hF : S₀.Forest) (hA : ∀ i, S₀.role i = .lead → ActiveAt S₀ N i) {i j : Fin k}
    (hs : S₀.Same i j) : F.Same i j := by
  induction hs with
  | refl a => exact Snap.Same.refl a
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ h1 h2 => exact h1.trans h2
  | rel a b hab =>
    have hs : S₀.Same a b := .rel _ _ hab
    have h1 : S₀.role a ≠ .neu := by
      rcases hab with ⟨b, g, -⟩ | ⟨g | g, -⟩ <;> rw [g] <;> decide
    obtain ⟨g1, g2⟩ := h.keep a h1
    by_cases ha : Active S₀ (F.reg a).lab
    · have h2 : S₀.role b ≠ .neu := by
        rcases hab with ⟨b, -, g, -⟩ | ⟨-, g, -⟩ <;> rw [g] <;> decide
      obtain ⟨g3, g4⟩ := h.keep b h2
      obtain ⟨r, τ, d, hT, hat⟩ := h.tree _ ha
      refine (h.same_root hT hat g1 rfl).trans (h.same_root hT hat g3 ?_).symm
      rw [g4, g2]; exact h.lab0 hF hA h1 hs (g2 ▸ ha)
    · exact .rel _ _ ((h.joined_fz hF hA ⟨g1, ha⟩).2 hab)

/-- The components of the snapshot. -/
def Cls (S₀ F : Snap n D k) (i j : Fin k) : Prop :=
  i = j ∨ (F.role i ≠ .neu ∧ F.role j ≠ .neu ∧
    ((Active S₀ (F.reg i).lab ∧ (F.reg i).lab = (F.reg j).lab) ∨
      (¬ Active S₀ (F.reg i).lab ∧ ¬ Active S₀ (F.reg j).lab ∧ S₀.Same i j)))

theorem cls_of_same (h : EndTrees S₀ F) (hF : S₀.Forest) (hA : ∀ i, S₀.role i = .lead → ActiveAt S₀ N i)
    {i j : Fin k} (hs : F.Same i j) : Cls S₀ F i j := by
  induction hs with
  | refl a => exact Or.inl rfl
  | symm a b _ ih =>
    rcases ih with rfl | ⟨h1, h2, ⟨h3, h4⟩ | ⟨h3, h4, h5⟩⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨h2, h1, Or.inl ⟨h4 ▸ h3, h4.symm⟩⟩
    · exact Or.inr ⟨h2, h1, Or.inr ⟨h4, h3, h5.symm⟩⟩
  | trans a b c _ _ ih1 ih2 =>
    rcases ih1 with rfl | ⟨h1, h2, h3⟩
    · exact ih2
    rcases ih2 with rfl | ⟨h1', h2', h3'⟩
    · exact Or.inr ⟨h1, h2, h3⟩
    refine Or.inr ⟨h1, h2', ?_⟩
    rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4, h5⟩
    · rcases h3' with ⟨-, g⟩ | ⟨g, -, -⟩
      · exact Or.inl ⟨h3, h4.trans g⟩
      · exact absurd (h4 ▸ h3) g
    · rcases h3' with ⟨g, -⟩ | ⟨-, g1, g2⟩
      · exact absurd g h4
      · exact Or.inr ⟨h3, g1, h5.trans g2⟩
  | rel a b hab =>
    right
    by_cases ha : Active S₀ (F.reg a).lab
    · obtain ⟨r, τ, d, hT, hat⟩ := h.tree _ ha
      obtain ⟨g1, g2, g3⟩ := h.joined_act hT hat rfl hab
      exact ⟨g1, g2, Or.inl ⟨ha, g3.symm⟩⟩
    · have h1 : F.role a ≠ .neu := by
        rcases hab with ⟨b, g, -⟩ | ⟨g | g, -⟩ <;> rw [g] <;> decide
      have g := (h.joined_fz hF hA ⟨h1, ha⟩).1 hab
      have g' := h.fz_same hF hA ⟨h1, ha⟩ (.rel _ _ g)
      exact ⟨h1, g'.1, Or.inr ⟨ha, g'.2, .rel _ _ g⟩⟩

theorem same_iff (h : EndTrees S₀ F) (hF : S₀.Forest) (hA : ∀ i, S₀.role i = .lead → ActiveAt S₀ N i)
    {i j : Fin k} : F.Same i j ↔ Cls S₀ F i j := by
  refine ⟨h.cls_of_same hF hA, ?_⟩
  rintro (rfl | ⟨h1, h2, ⟨h3, h4⟩ | ⟨-, -, h5⟩⟩)
  · exact Snap.Same.refl i
  · obtain ⟨r, τ, d, hT, hat⟩ := h.tree _ h3
    exact (h.same_root hT hat h1 rfl).trans (h.same_root hT hat h2 h4.symm).symm
  · exact h.mono hF hA h5

theorem same_act (h : EndTrees S₀ F) (hF : S₀.Forest) (hA : ∀ i, S₀.role i = .lead → ActiveAt S₀ N i)
    {i j : Fin k} (hi : F.role i ≠ .neu) (ha : Active S₀ (F.reg i).lab) :
    F.Same i j ↔ F.role j ≠ .neu ∧ (F.reg j).lab = (F.reg i).lab := by
  rw [h.same_iff hF hA]
  constructor
  · rintro (rfl | ⟨-, h2, ⟨-, h4⟩ | ⟨h3, -⟩⟩)
    · exact ⟨hi, rfl⟩
    · exact ⟨h2, h4.symm⟩
    · exact absurd ha h3
  · rintro ⟨h1, h2⟩; exact Or.inr ⟨hi, h1, Or.inl ⟨ha, h2.symm⟩⟩

theorem same_fz (h : EndTrees S₀ F) (hF : S₀.Forest) (hA : ∀ i, S₀.role i = .lead → ActiveAt S₀ N i)
    {i j : Fin k} (hi : Fz S₀ F i) : F.Same i j ↔ S₀.Same i j := by
  rw [h.same_iff hF hA]
  constructor
  · rintro (rfl | ⟨-, -, ⟨h3, -⟩ | ⟨-, -, h5⟩⟩)
    · exact Snap.Same.refl i
    · exact absurd h3 hi.2
    · exact h5
  · intro h1
    have h2 := h.fz_same hF hA hi h1
    exact Or.inr ⟨hi.1, h2.1, Or.inr ⟨hi.2, h2.2, h1⟩⟩

/-! ### The forest -/

theorem chained_fz (h : EndTrees S₀ F) (L : List (Fin k × Bool)) : ∀ o,
    (∀ x ∈ L, Fz S₀ F x.1) → S₀.Chained o L → F.Chained o L := by
  induction L with
  | nil => intro o _ h1; exact h1
  | cons x L ih =>
    rintro o hx ⟨h1, h2⟩
    obtain ⟨-, a2, a3⟩ := h.frozen x.1 (hx x List.mem_cons_self).1 (hx x List.mem_cons_self).2
    refine ⟨?_, ?_⟩
    · rw [h1, a3, h.graph]; unfold upPort; rw [a2]
    · have := ih _ (fun y hy => hx y (List.mem_cons_of_mem _ hy)) h2
      unfold nextPort at this ⊢; rw [a2]; exact this

/-- The child lists of a tree with a label that had a leader. -/
theorem kids_act (h : EndTrees S₀ F) (hT : TreeInv F l none d (r, false) τ) {j : Fin k}
    (hl : ∀ {i b}, F.Points i b j → b = true ∧ (F.reg i).lab = l)
    (h1 : F.role j = .stl) (h2 : (F.reg j).lab = l) :
    ∃ L : List (Fin k × Bool), L.Nodup ∧ (∀ x, x ∈ L ↔ F.Points x.1 x.2 j) ∧ F.Chained (F.reg j).rec0.kid L := by
  obtain ⟨a, ha, hrep⟩ := hT.shape
  have hsites : ∀ x, x ∈ τ.sites ↔ x = (r, false) ∨ x ∈ a.sites := by
    intro x; rw [ha]; simp [Kids.sites]
  have hnd : (r, false) ∉ a.sites ∧ a.sites.Nodup := by
    have := hT.nodup; rw [ha] at this; simpa [Kids.sites] using this
  have own : ∀ x ∈ τ.sites, x.2 = false ∧ F.role x.1 = .stl ∧ (F.reg x.1).lab = l :=
    fun x hx => h.own_iff.1 ((hT.all x).1 hx)
  -- the child list of a site
  have childs : ∀ x ∈ τ.sites, ∃ c, Rep F none x (siteRec F x).kid c ∧ c.sites.Nodup ∧
      ∀ z ∈ c.sites, z ∈ τ.sites := by
    intro x hx
    rcases (hsites x).1 hx with rfl | hx
    · exact ⟨a, hrep, hnd.2, fun z hz => (hsites z).2 (Or.inr hz)⟩
    · obtain ⟨c, c1, c2, c3⟩ := rep_childs a _ _ hrep hnd.2 x hx
      exact ⟨c, c1, c2, fun z hz => (hsites z).2 (Or.inr (c3 z hz))⟩
  have parent : ∀ x ∈ τ.sites, x ≠ (r, false) → ∃ z ∈ τ.sites, ∃ c, Rep F none z (siteRec F z).kid c ∧ x ∈ tops c ∧
      ∀ z ∈ c.sites, z ∈ τ.sites := by
    intro x hx hne
    rcases rep_parent a _ _ hrep x (((hsites x).1 hx).resolve_left hne) with g | ⟨z, g1, c, g2, g3, g4⟩
    · exact ⟨_, (hsites _).2 (Or.inl rfl), a, hrep, g, fun z hz => (hsites z).2 (Or.inr hz)⟩
    · exact ⟨z, (hsites _).2 (Or.inr g1), c, g2, g3, fun z hz => (hsites z).2 (Or.inr (g4 z hz))⟩
  have pts : ∀ z c, z.2 = false → F.role z.1 = .stl → Rep F none z (siteRec F z).kid c →
      ∀ x ∈ tops c, x.2 = false → F.role x.1 = .stl → F.Points x.1 true z.1 := by
    rintro ⟨z, _⟩ c rfl hz hc ⟨x, _⟩ hx rfl hxs
    obtain ⟨v, u, p, e1, e2, e3, e4⟩ := rep_tops c _ _ hc _ hx
    have e1 : F.pos z = v := Option.some.inj e1
    have e3 : F.pos x = u := Option.some.inj e3
    exact ⟨hxs, hz, _, e4, by dsimp only; rw [e3, e1]; exact (SyncLinearUnify.hop_rev e2).1⟩
  have hj : ((j, false) : Site k) ∈ τ.sites := (hT.all _).2 (h.own_iff.2 ⟨rfl, h1, h2⟩)
  obtain ⟨c, c1, c2, c3⟩ := childs _ hj
  have htop : ∀ x ∈ tops c, x ∈ τ.sites := fun x hx => c3 x ((tops_sub c).subset hx)
  refine ⟨(tops c).map fun x : Site k => (x.1, true), ?_, ?_, rep_chained c _ _ c1 fun x hx => (own x (htop x hx)).1⟩
  · refine List.Nodup.map_on (fun x hx y hy hxy => ?_) ((tops_sub c).nodup c2)
    exact Prod.ext (Prod.mk.inj hxy).1 ((own x (htop x hx)).1.trans (own y (htop y hy)).1.symm)
  · rintro ⟨i, b⟩
    rw [List.mem_map]
    constructor
    · rintro ⟨x, hx, e⟩
      obtain ⟨q1, q2, -⟩ := own x (htop x hx)
      cases e
      exact pts (j, false) c rfl h1 c1 x hx q1 q2
    · intro hP
      obtain ⟨rfl, hil⟩ := hl hP
      have hi : ((i, false) : Site k) ∈ τ.sites := (hT.all _).2 (h.own_iff.2 ⟨rfl, hP.1, hil⟩)
      have hne : ((i, false) : Site k) ≠ (r, false) := by
        intro e
        have := hT.rootRec.2.1
        obtain ⟨-, -, p, g, -⟩ := hP
        rw [← e, show (siteRec F (i, false)).par = some p from g] at this; cases this
      obtain ⟨z, hz, c', q1, q2, q3⟩ := parent _ hi hne
      obtain ⟨z1, z2, -⟩ := own z hz
      obtain ⟨hs, -, p, g1, g2⟩ := hP
      obtain ⟨-, -, p', g3, g4⟩ := pts z c' z1 z2 q1 _ q2 rfl hs
      rw [g1] at g3; cases g3
      rw [g2] at g4
      have ez : z.1 = j := by
        by_contra e
        exact h.apart j z.1 (Ne.symm e) (Or.inl h1) (Or.inl z2) (Option.some.inj g4)
      have ez : z = (j, false) := Prod.ext ez z1
      subst ez
      have ec : c' = c := rep_unique h.site_apart c _ _ c' (fun x hx => ((hT.all x).1 (c3 x hx)).1)
        (fun x hx => ((hT.all x).1 (q3 x hx)).1) c1 q1
      exact ⟨(i, false), ec ▸ q2, rfl⟩


/-- **The clause on the roots at the end of phase G** (`Snap.RootTop`). -/
theorem rootTop (h : EndTrees S₀ F) (hT₀ : ∀ i, S₀.role i = .stl → (S₀.reg i).rec0.root = true →
      (S₀.reg i).rec0.par = none ∧ (S₀.reg i).rec0.link = none) :
    ∀ i, F.role i = .stl → (F.reg i).rec0.root = true →
      (F.reg i).rec0.par = none ∧ (F.reg i).rec0.link = none := by
  intro i hi hr
  by_cases ha : Active S₀ (F.reg i).lab
  · obtain ⟨r, τ, d, hT, -⟩ := h.tree _ ha
    have ho : OwnSite F (F.reg i).lab (i, false) := h.own_iff.2 ⟨rfl, hi, rfl⟩
    have e : ((i, false) : Site k) = (r, false) := hT.oneRoot _ ho hr
    have h1 := hT.rootRec.2.1
    rw [← e] at h1
    exact ⟨h1, (hT.plain _ ho).1⟩
  · obtain ⟨a1, a2, -⟩ := h.frozen i (by rw [hi]; decide) ha
    rw [a2] at hr ⊢
    exact hT₀ i (a1.symm.trans hi) hr

/-- **The pointer invariant at the end of phase G.** -/
theorem forest (h : EndTrees S₀ F) (hF : S₀.Forest) (hA : ∀ i, S₀.role i = .lead → ActiveAt S₀ N i) :
    F.Forest := by
  classical
  have hrs : ∀ {l r τ d}, TreeInv F l none d (r, false) τ → F.role r = .stl ∧ (F.reg r).lab = l := by
    intro l r τ d hT
    obtain ⟨a, ha, -⟩ := hT.shape
    exact (h.own_iff.1 ((hT.all (r, false)).1 (by rw [ha]; simp [Kids.sites]))).2
  have hne : ∀ {i}, F.role i = .stl → F.role i ≠ .neu := fun g => by rw [g]; decide
  -- where a pointer to an active tree comes from
  have hto : ∀ {i j b}, F.Points i b j → Active S₀ (F.reg j).lab → b = true ∧ (F.reg i).lab = (F.reg j).lab := by
    intro i j b hP ha
    have g := (h.same_act hF hA (hne hP.2.1) ha).1 (Snap.Same.symm (.rel _ _ (Or.inl ⟨b, hP⟩)))
    refine ⟨?_, g.2⟩
    obtain ⟨r, τ, d, hT, -⟩ := h.tree _ ha
    obtain ⟨g1, -, p, g3, -⟩ := hP
    cases b with
    | true => rfl
    | false =>
      have := (hT.plain _ (h.own_iff.2 ⟨rfl, g1, g.2⟩ : OwnSite F _ (i, false))).1
      rw [show (siteRec F (i, false)).link = some p from g3] at this; cases this
  refine ⟨⟨h.apart, ?_, ?_, ?_, ?_, ?_, ?_⟩, h.rootTop hF.top⟩
  · intro i hi
    have h1 : F.role i ≠ .neu := by rcases hi with g | g <;> rw [g] <;> decide
    by_cases ha : Active S₀ (F.reg i).lab
    · obtain ⟨r, τ, d, hT, hat⟩ := h.tree _ ha
      exact ⟨r, (hrs hT).1, hat i h1 (by rcases hi with g | g <;> rw [g] <;> decide) rfl⟩
    · obtain ⟨j, q1, q2⟩ := hF.home i (by rw [← (h.frozen i h1 ha).1]; exact hi)
      rcases (h.joined_fz hF hA ⟨h1, ha⟩).2 (Or.inr ⟨by rw [← (h.frozen i h1 ha).1]; exact hi, q1, q2⟩) with
        ⟨b, g⟩ | ⟨-, g1, g2⟩
      · have := g.1; rcases hi with g | g <;> rw [g] at this <;> cases this
      · exact ⟨j, g1, g2⟩
  · intro i b hi hb
    by_cases ha : Active S₀ (F.reg i).lab
    · obtain ⟨r, τ, d, hT, hat⟩ := h.tree _ ha
      have ho : OwnSite F (F.reg i).lab (i, false) := h.own_iff.2 ⟨rfl, hi, rfl⟩
      cases b with
      | false => exact absurd (hT.plain _ ho).1 hb
      | true =>
        have e : i ≠ r := by rintro rfl; exact hb hT.rootRec.2.1
        obtain ⟨-, -, w, -, -, -, -, -, g⟩ := h.parent_of hT hi rfl e
        exact ⟨_, g⟩
    · obtain ⟨a1, a2, -⟩ := h.frozen i (hne hi) ha
      obtain ⟨j, hj⟩ := hF.ups i b (a1.symm.trans hi) (by unfold upPort at hb ⊢; rw [← a2]; exact hb)
      exact ⟨j, (h.points_fz hF hA ⟨hne hi, ha⟩).2 hj⟩
  · intro j hj
    by_cases ha : Active S₀ (F.reg j).lab
    · obtain ⟨r, τ, d, hT, hat⟩ := h.tree _ ha
      exact h.kids_act hT (fun hP => hto hP ha) hj rfl
    · have hfz : Fz S₀ F j := ⟨hne hj, ha⟩
      obtain ⟨a1, a2, -⟩ := h.frozen j (hne hj) ha
      obtain ⟨L, L1, L2, L3⟩ := hF.kids j (a1.symm.trans hj)
      have hL : ∀ x ∈ L, Fz S₀ F x.1 := fun x hx =>
        h.fz_same hF hA hfz (Snap.Same.symm (.rel _ _ (Or.inl ⟨x.2, (L2 x).1 hx⟩)))
      refine ⟨L, L1, fun x => ⟨fun hx => (h.points_fz hF hA (hL x hx)).2 ((L2 x).1 hx), fun hx => ?_⟩, ?_⟩
      · have g := (h.same_fz hF hA hfz).1 (Snap.Same.symm (.rel _ _ (Or.inl ⟨x.2, hx⟩)))
        exact (L2 x).2 ((h.points_fz hF hA (h.fz_same hF hA hfz g)).1 hx)
      · rw [a2]; exact h.chained_fz L _ hL L3
  · intro i hi
    by_cases ha : Active S₀ (F.reg i).lab
    · obtain ⟨r, τ, d, hT, hat⟩ := h.tree _ ha
      obtain ⟨r1, r2⟩ := hrs hT
      have hsm : ∀ j, F.Same i j ↔ F.role j ≠ .neu ∧ (F.reg j).lab = (F.reg i).lab :=
        fun j => h.same_act hF hA hi ha
      have e : F.edges i = ((F.settled i).erase r).image fun j => (j, true) := by
        ext ⟨j, b⟩
        simp only [Snap.edges, Snap.settled, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_erase, F.mem_team, Prod.mk.injEq]
        constructor
        · rintro ⟨g1, g2, g3⟩
          have ho : OwnSite F (F.reg i).lab (j, false) := h.own_iff.2 ⟨rfl, g2, ((hsm j).1 g1).2⟩
          cases b with
          | false => exact absurd (hT.plain _ ho).1 g3
          | true => exact ⟨j, ⟨by rintro rfl; exact g3 hT.rootRec.2.1, g1, g2⟩, rfl, rfl⟩
        · rintro ⟨j', ⟨g1, g2, g3⟩, rfl, rfl⟩
          obtain ⟨-, -, w, -, -, -, -, -, -, -, p, g4, -⟩ := h.parent_of hT g3 ((hsm j').1 g2).2 g1
          exact ⟨g2, g3, by rw [g4]; simp⟩
      have hr : r ∈ F.settled i :=
        Finset.mem_filter.2 ⟨F.mem_team.2 ((hsm r).2 ⟨hne r1, r2⟩), r1⟩
      rw [e, Finset.card_image_of_injective _ (fun a b g => (Prod.mk.inj g).1), Finset.card_erase_add_one hr]
    · have hfz : Fz S₀ F i := ⟨hi, ha⟩
      have key : ∀ {j}, F.Same i j → Fz S₀ F j := fun g => h.fz_same hF hA hfz ((h.same_fz hF hA hfz).1 g)
      have e1 : F.edges i = S₀.edges i := by
        ext ⟨j, b⟩
        simp only [Snap.edges, Finset.mem_filter, Finset.mem_univ, true_and, ← h.same_fz hF hA hfz]
        refine and_congr_right fun g => ?_
        obtain ⟨b1, b2, -⟩ := h.frozen j (key g).1 (key g).2
        unfold upPort; rw [b1, b2]
      have e2 : F.settled i = S₀.settled i := by
        ext j
        simp only [Snap.settled, Finset.mem_filter, Snap.mem_team, ← h.same_fz hF hA hfz]
        refine and_congr_right fun g => ?_
        rw [(h.frozen j (key g).1 (key g).2).1]
      rw [e1, e2]; exact hF.tree i (h.fz_old hfz)
  · intro i hi
    by_cases ha : Active S₀ (F.reg i).lab
    · obtain ⟨r, τ, d, hT, hat⟩ := h.tree _ ha
      obtain ⟨r1, r2⟩ := hrs hT
      refine ⟨r, ⟨(h.same_act hF hA hi ha).2 ⟨hne r1, r2⟩, r1, hT.rootRec.1⟩, ?_⟩
      rintro j ⟨g1, g2, g3⟩
      exact congrArg Prod.fst (hT.oneRoot (j, false)
        (h.own_iff.2 ⟨rfl, g2, ((h.same_act hF hA hi ha).1 g1).2⟩) g3)
    · have hfz : Fz S₀ F i := ⟨hi, ha⟩
      obtain ⟨r, ⟨q1, q2, q3⟩, q4⟩ := hF.root i (h.fz_old hfz)
      have g := h.fz_same hF hA hfz q1
      obtain ⟨b1, b2, -⟩ := h.frozen r g.1 g.2
      refine ⟨r, ⟨(h.same_fz hF hA hfz).2 q1, b1.trans q2, by rw [b2]; exact q3⟩, ?_⟩
      rintro j ⟨g1, g2, g3⟩
      have g1 := (h.same_fz hF hA hfz).1 g1
      have g' := h.fz_same hF hA hfz g1
      obtain ⟨b1, b2, -⟩ := h.frozen j g'.1 g'.2
      exact q4 j ⟨g1, b1.symm.trans g2, by rw [← b2]; exact g3⟩
  · intro i hi
    by_cases ha : Active S₀ (F.reg i).lab
    · obtain ⟨ld, h1, h2⟩ := id ha
      have h1' : S₀.role ld ≠ .neu := by rw [h1]; decide
      obtain ⟨j, q1, q2⟩ := hF.label ld h1'
      obtain ⟨g1, g2⟩ := h.keep ld h1'
      refine ⟨j, Snap.Same.trans ((h.same_act hF hA hi ha).2 ⟨g1, g2.trans h2⟩) (h.mono hF hA q1), ?_⟩
      rw [h.same, q2, h2]
    · have hfz : Fz S₀ F i := ⟨hi, ha⟩
      obtain ⟨j, q1, q2⟩ := hF.label i (h.fz_old hfz)
      exact ⟨j, h.mono hF hA q1, by rw [h.same, q2, (h.keep i (h.fz_old hfz)).2]⟩

end EndTrees

/-! ## The snapshot at the end of phase G -/

section End
variable {S₀ S F : Snap n D k} {N j : ℕ}

theorem endNorm_role (a : Reg) : (endNorm N a).role = a.role ∧ (endNorm N a).id = a.id ∧
    (a.role ≠ .neu → (endNorm N a).lab = a.lab) ∧
    (a.role = .stl → (endNorm N a).rec0 = a.rec0 ∧ (endNorm N a).two = false) ∧
    (a.role = .lead → (endNorm N a).ev = a.ev ∧ (endNorm N a).mode = .idle) := by
  unfold endNorm
  cases h : a.role <;>
    exact ⟨by rfl, by rfl, fun g => (by first | rfl | exact absurd rfl g),
      fun g => (by first | exact ⟨rfl, rfl⟩ | cases g), fun g => (by first | exact ⟨rfl, rfl⟩ | cases g)⟩

/-- `F` is the end of the last slot, which began with `S` and in which nobody did anything. -/
structure Ended (S₀ S F : Snap n D k) (N j : ℕ) : Prop where
  grow : GrowInv S₀ S N j
  regs : ∀ i, PhaseReg N (G0 N) (S₀.reg i)
  pos0 : 0 < j
  idle : ∀ i, S.role i = .lead → (S.reg i).mode = .idle
  graph : F.G = S.G
  graph0 : S.G = S₀.G
  pos : ∀ i, F.pos i = S.pos i
  reg : ∀ i, F.reg i = endNorm N (S.reg i)
  same : ∀ i, (F.reg i).id = (S₀.reg i).id
  ids : ∀ i j, (S₀.reg i).id = (S₀.reg j).id → i = j

namespace Ended

theorem role (h : Ended S₀ S F N j) (i : Fin k) : F.role i = S.role i := by
  unfold Snap.role; rw [h.reg i]; exact (endNorm_role _).1

theorem lab (h : Ended S₀ S F N j) {i : Fin k} (hi : S.role i ≠ .neu) : (F.reg i).lab = (S.reg i).lab := by
  rw [h.reg i]; exact (endNorm_role _).2.2.1 hi

theorem stl (h : Ended S₀ S F N j) {i : Fin k} (hi : S.role i = .stl) :
    (F.reg i).rec0 = (S.reg i).rec0 ∧ (F.reg i).two = false ∧ (S.reg i).two = false := by
  obtain ⟨h1, h2⟩ := (endNorm_role (N := N) (S.reg i)).2.2.2.1 hi
  rw [h.reg i]; exact ⟨h1, h2, rest_one h.grow h.regs h.idle i hi⟩

theorem site (h : Ended S₀ S F N j) {x : Site k} (hx : IsSite S x) : x.2 = false ∧ IsSite F x ∧
    siteRec F x = siteRec S x ∧ sitePos F x = sitePos S x ∧ (F.reg x.1).lab = (S.reg x.1).lab := by
  obtain ⟨h1, h2, h3⟩ := h.stl hx.1
  obtain ⟨i, c⟩ := x
  obtain rfl : c = false := by
    by_contra g
    have := hx.2 (by simpa using g)
    dsimp only at h3; rw [h3] at this; cases this
  exact ⟨rfl, ⟨(h.role i).trans hx.1, fun g => by cases g⟩, h1, congrArg some (h.pos i),
    h.lab (by rw [hx.1]; decide)⟩

theorem site' (h : Ended S₀ S F N j) {x : Site k} (hx : IsSite F x) : IsSite S x := by
  have h1 : S.role x.1 = .stl := (h.role x.1).symm.trans hx.1
  refine ⟨h1, fun g => ?_⟩
  have := hx.2 g
  rw [(h.stl h1).2.1] at this; cases this

theorem moved (h : Ended S₀ S F N j) (l : ℕ) : Moved S F l id := by
  refine ⟨fun x hx => ?_, fun y hy => ?_, fun x y _ _ e => e⟩
  · obtain ⟨-, h1, h2, h3, h4⟩ := h.site hx.1
    exact ⟨⟨h1, h4.trans hx.2⟩, h2, h3⟩
  · have h1 := h.site' hy.1
    exact ⟨y, ⟨h1, (h.site h1).2.2.2.2.symm.trans hy.2⟩, rfl⟩

theorem foreign (h : Ended S₀ S F N j) {l : ℕ} {u : Fin n} (hu : Foreign S l u) : Foreign F l u := by
  obtain ⟨x, h1, h2, h3⟩ := hu
  obtain ⟨-, g1, -, g3, g4⟩ := h.site h1
  exact ⟨x, g1, by rw [g4]; exact h2, g3.trans h3⟩

/-- The tree of a leader. -/
theorem lead_tree (h : Ended S₀ S F N j) {ld : Fin k} (hl : S.role ld = .lead) :
    ∃ r τ, TreeInv F (S.reg ld).lab none ((S.reg ld).ev = .meet) (r, false) τ ∧
      (∀ i, F.role i ≠ .neu → F.role i ≠ .stl → (F.reg i).lab = (S.reg ld).lab → F.pos i = F.pos r) ∧
      EventOk N (S.reg ld) ∧ crew F (S.reg ld).lab = (S.reg ld).s ∧
      ((S.reg ld).ev = .big ∨ (S.reg ld).ev = .meet) := by
  have hm := h.idle ld hl
  obtain ⟨g1, g2, -⟩ := leadInv_zero (h.grow.lead ld hl) (Or.inr (Or.inr hm))
  obtain ⟨b, w, r, τ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := leadInv_data (h.grow.lead ld hl) g1 g2
  unfold ModeInv at h8
  rw [hm] at h8
  obtain ⟨rfl, hr, -, -, -, -, hev⟩ := h8
  obtain ⟨w1, -⟩ := h.site h1.1
  obtain ⟨i₀, c⟩ := w
  dsimp only at w1; subst w1
  have hb : S.pos i₀ = b := Option.some.inj h2
  refine ⟨i₀, kmap id τ, treeInv_moved h.graph (h.moved _) (fun _ u => h.foreign) h4, fun i i1 i2 i3 => ?_, h7, ?_, ?_⟩
  · rw [h.role] at i1 i2
    rw [h.lab i1] at i3
    rw [h.pos, h.pos, hb]
    cases hi : S.role i with
    | neu => exact absurd hi i1
    | stl => exact absurd hi i2
    | lead => rw [growInv_only h.grow hi hl i3]; exact h3
    | free =>
      refine (hr i ?_).1
      have hi : (S.reg i).role = .free := hi
      unfold Mate mate
      simp [hi, i3, (h.grow.rest i i1).2.2.2.2.1]
  · rw [← h6]
    refine crew_congr fun i => ?_
    rw [h.role]
    exact and_congr_right fun g => by rw [h.lab g]
  · rcases hev with g | g
    · exact absurd g.1 (by have := h.pos0; omega)
    · exact g.2

theorem trees (h : Ended S₀ S F N j) : EndTrees S₀ F := by
  have hg := h.grow
  refine ⟨h.graph.trans h.graph0, h.same, h.ids, fun i hi => (h.stl ((h.role i).symm.trans hi)).2.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab ha hb
    rw [h.role] at ha hb
    rw [h.pos, h.pos]
    intro e
    have hs : ∀ {i}, S.role i = .stl → IsSite S (i, false) := fun g => ⟨g, fun g' => by cases g'⟩
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hab (congrArg Prod.fst (hg.apart (a, false) (b, false) _ (hs ha) (hs hb) rfl (congrArg some e.symm)))
    · exact (hg.neutralApart b hb).1 _ (hs ha) (congrArg some e)
    · exact (hg.neutralApart a ha).1 _ (hs hb) (congrArg some e.symm)
    · exact hab ((hg.neutralApart a ha).2 b hb e)
  · intro i hi
    obtain ⟨g1, g2⟩ := hg.keep i hi
    exact ⟨by rw [h.role]; exact g1, (h.lab g1).trans g2⟩
  · intro i h1 h2
    rw [h.role] at h2
    rw [h.lab h2]; exact hg.taken i h1 h2
  · intro i h1 h2
    rw [h.role] at h1
    rw [h.lab h1] at h2
    obtain ⟨g1, g2⟩ := hg.frozen i h1 h2
    have g3 : S.role i = S₀.role i := by unfold Snap.role; rw [g1]
    refine ⟨(h.role i).trans g3, ?_, (h.pos i).trans g2⟩
    cases hi : S.role i with
    | neu => exact absurd hi h1
    | stl => rw [(h.stl hi).1, g1]
    | lead => exact absurd (growInv_active hg hi) h2
    | free =>
      have e1 : (F.reg i).rec0 = {} := by
        rw [h.reg i]; unfold endNorm; rw [show (S.reg i).role = .free from hi]; rfl
      have e2 : (S₀.reg i).role = .free := g3.symm.trans hi
      rw [e1]
      rcases h.regs i with g | ⟨_, _, g, -⟩ | ⟨_, g⟩ | ⟨_, _, _, _, g⟩ <;> rw [g] at e2 ⊢
      · rfl
      · cases e2
      · rfl
      · rfl
  · intro l ha
    by_cases hl : ∃ ld, S.role ld = .lead ∧ (S.reg ld).lab = l
    · obtain ⟨ld, h1, rfl⟩ := hl
      obtain ⟨r, τ, g1, g2, -⟩ := h.lead_tree h1
      exact ⟨r, τ, _, g1, g2⟩
    · obtain ⟨h1, ⟨r, c⟩, τ, h2⟩ := hg.done l ha fun i g1 g2 => hl ⟨i, g1, g2⟩
      have hr : OwnSite S l (r, c) := by
        obtain ⟨a, e, -⟩ := h2.shape
        exact (h2.all _).1 (by rw [e]; simp [Kids.sites])
      obtain rfl : c = false := (h.site hr.1).1
      refine ⟨r, kmap id τ, False, treeInv_moved h.graph (h.moved l) (fun _ u => h.foreign) h2, fun i i1 i2 i3 => ?_⟩
      rw [h.role] at i1 i2
      rw [h.lab i1] at i3
      exact absurd (h1 i i1 i3).1 i2

/-- The registers at the end of phase G. -/
theorem phase (h : Ended S₀ S F N j) (i : Fin k) : PhaseReg N (L0 N) (F.reg i) := by
  have e := h.reg i
  cases hi : S.role i with
  | neu =>
    have hi : (S.reg i).role = .neu := hi
    left; rw [e]; unfold endNorm; rw [hi]; rfl
  | stl =>
    have hi' : (S.reg i).role = .stl := hi
    refine Or.inr (Or.inl ⟨(S.reg i).lab, (S.reg i).rec0, by rw [e]; unfold endNorm; rw [hi']; rfl, ?_⟩)
    have hF : F.role i = .stl := (h.role i).trans hi
    by_cases ha : Active S₀ (F.reg i).lab
    · obtain ⟨r, τ, d, hT, -⟩ := h.trees.tree _ ha
      have := (hT.plain _ (h.trees.own_iff.2 ⟨rfl, hF, rfl⟩ : OwnSite F _ (i, false))).2.2
      rw [← (h.stl hi).1]; exact this
    · obtain ⟨g1, g2, -⟩ := h.trees.frozen i (by rw [hF]; decide) ha
      rw [← (h.stl hi).1, g2]
      exact (phase_stl (h.regs i) (g1.symm.trans hF)).2.1
  | free =>
    have hi : (S.reg i).role = .free := hi
    exact Or.inr (Or.inr (Or.inl ⟨(S.reg i).lab, by rw [e]; unfold endNorm; rw [hi]; rfl⟩))
  | lead =>
    have hi : (S.reg i).role = .lead := hi
    exact Or.inr (Or.inr (Or.inr ⟨(S.reg i).lab, _, _, _, by rw [e]; unfold endNorm; rw [hi]; rfl⟩))

variable {S₁ : Snap n D k}

/-- The number of robots of a component whose label had a leader. -/
theorem team_act (h : Ended S₀ S F N j) (hU : Unified S₁ S₀ N) {i : Fin k} (hi : F.role i ≠ .neu)
    (ha : Active S₀ (F.reg i).lab) : (F.team i).card = crew F (F.reg i).lab := by
  unfold crew
  congr 1
  ext a
  rw [F.mem_team, h.trees.same_act hU.forest (fun _ => active_lead hU) hi ha]
  simp

/-- **A leader with the event `meet` has met a foreign tree.** -/
theorem meets (h : Ended S₀ S F N j) (hU : Unified S₁ S₀ N) {ld : Fin k} (hl : F.role ld = .lead)
    (he : (F.reg ld).ev = .meet) : ∃ v p y, MeetAt F N ld v p y := by
  have hA : ∀ i, S₀.role i = .lead → ActiveAt S₀ N i := fun _ => active_lead hU
  have hE := h.trees
  have hS : S.role ld = .lead := (h.role ld).symm.trans hl
  have hn : F.role ld ≠ .neu := by rw [hl]; decide
  have hlab : (F.reg ld).lab = (S.reg ld).lab := h.lab (by rw [hS]; decide)
  have hev : (S.reg ld).ev = .meet := by
    rw [h.reg ld, ((endNorm_role (S.reg ld)).2.2.2.2 hS).1] at he; exact he
  have ha : Active S₀ (F.reg ld).lab := by rw [hlab]; exact growInv_active h.grow hS
  have hsm : ∀ i, F.Same ld i ↔ F.role i ≠ .neu ∧ (F.reg i).lab = (F.reg ld).lab :=
    fun i => hE.same_act hU.forest hA hn ha
  obtain ⟨r, τ, hT, hat, h7, h8, -⟩ := h.lead_tree hS
  rw [← hlab] at hT hat h8
  obtain ⟨⟨x, c⟩, v, p, u, d1, d2, d3, d4, ⟨⟨y, c'⟩, f1, f2, f3⟩, d6⟩ := hT.doors hev
  obtain ⟨x1, x2, x3⟩ := hE.own_iff.1 d1
  obtain ⟨y1, y2, -⟩ := hE.own_iff.1 (⟨f1, rfl⟩ : OwnSite F _ (y, c'))
  dsimp only at x1 x2 x3 y1 y2 f2; subst x1 y1
  have hr : OwnSite F (F.reg ld).lab (r, false) := by
    obtain ⟨a, e, -⟩ := hT.shape
    exact (hT.all _).1 (by rw [e]; simp [Kids.sites])
  obtain ⟨-, r1, r2⟩ := hE.own_iff.1 hr
  have hne : ∀ {i}, F.role i = .stl → F.role i ≠ .neu := fun g => by rw [g]; decide
  refine ⟨x, p, y, ⟨hl, fun i g1 g2 => ?_, fun i g1 => ((hsm i).1 g1).2, fun i g1 => ?_,
    ⟨r, (hsm r).2 ⟨hne r1, r2⟩, r1, hT.rootRec.1, fun i g1 g2 => ?_⟩, ?_⟩, he, (hsm x).2 ⟨hne x2, x3⟩, x2, d3, ?_,
    y2, fun g => f2 ((hsm y).1 g).2, fun i q g1 g2 g3 => ?_⟩
  · have g3 : S.role i = .lead := (h.role i).symm.trans g2
    refine growInv_only h.grow g3 hS ?_
    rw [← h.lab (by rw [g3]; decide), ((hsm i).1 g1).2, hlab]
  · obtain ⟨g2, g3⟩ := (hsm i).1 g1
    cases hi : F.role i with
    | neu => exact absurd hi g2
    | stl => exact (hT.plain _ (hE.own_iff.2 ⟨rfl, hi, g3⟩ : OwnSite F _ (i, false))).1
    | free =>
      have hi : (S.reg i).role = .free := (h.role i).symm.trans hi
      rw [h.reg i]; unfold endNorm; rw [hi]; rfl
    | lead =>
      have hi : (S.reg i).role = .lead := (h.role i).symm.trans hi
      rw [h.reg i]; unfold endNorm; rw [hi]; rfl
  · obtain ⟨g3, g4⟩ := (hsm i).1 g1
    exact hat i g3 g2 g4
  · rw [h.team_act hU hn ha, h8]
    unfold EventOk at h7; rw [hev] at h7; exact h7.2
  · rw [show F.pos x = v from Option.some.inj d2, d4, ← show F.pos y = u from Option.some.inj f3]
  · have := d6 (i, false) (hE.own_iff.2 ⟨rfl, g2, ((hsm i).1 g1).2⟩)
      (by rw [show (siteRec F (i, false)).door = some q from g3]; simp)
    exact congrArg Prod.fst this

/-- **The state after phase G**, all clauses but `forest`, which is a hypothesis here (`EndTrees.forest`). -/
theorem grown (h : Ended S₀ S F N j) (hU : Unified S₁ S₀ N) (hF : F.Forest) : Grown S₀ F N := by
  have hA : ∀ i, S₀.role i = .lead → ActiveAt S₀ N i := fun _ => active_lead hU
  have hE := h.trees
  have hmono : ∀ i a, S₀.Same i a → F.Same i a := fun i a => hE.mono hU.forest hA
  refine ⟨hF, h.phase, hmono, fun i hi => ?_, fun i hi => ?_, fun ld => h.meets hU⟩
  · by_cases h0 : S₀.role i = .neu
    · have ha := hE.taken i h0 hi
      obtain ⟨ld, h1, h2⟩ := id ha
      have h1 : S₀.role ld ≠ .neu := by rw [h1]; decide
      obtain ⟨g1, g2⟩ := hE.keep ld h1
      exact ⟨ld, h1, (hE.same_act hU.forest hA hi ha).2 ⟨g1, g2.trans h2⟩⟩
    · exact ⟨i, h0, Snap.Same.refl i⟩
  · have hn : F.role i ≠ .neu := by rcases hi with g | g <;> rw [g] <;> decide
    have hs : S.role i ≠ .stl := by rw [← h.role]; rcases hi with g | g <;> rw [g] <;> decide
    have hn' : S.role i ≠ .neu := by rw [← h.role]; exact hn
    by_cases ha : Active S₀ (F.reg i).lab
    · obtain ⟨ld, h1, h2⟩ : ∃ ld, S.role ld = .lead ∧ (S.reg ld).lab = (F.reg i).lab := by
        by_contra g
        exact hs ((h.grow.done _ ha fun ld g1 g2 => g ⟨ld, g1, g2⟩).1 i hn' (h.lab hn').symm).1
      have h1' : F.role ld = .lead := (h.role ld).trans h1
      have h3 : (F.reg ld).lab = (F.reg i).lab := (h.lab (by rw [h1]; decide)).trans h2
      obtain ⟨r, τ, -, -, h7, h8, h9⟩ := h.lead_tree h1
      rcases h9 with h9 | h9
      · left
        rw [h.team_act hU hn ha, ← h2, h8]
        unfold EventOk at h7; rw [h9] at h7; exact h7.2
      · right
        obtain ⟨v, p, y, hM⟩ := h.meets hU h1' (by rw [h.reg ld, ((endNorm_role (S.reg ld)).2.2.2.2 h1).1]; exact h9)
        exact ⟨ld, v, p, y, (hE.same_act hU.forest hA hn ha).2 ⟨by rw [h1']; decide, h3⟩, hM⟩
    · left
      have h0 : S₀.role i ≠ .neu := hE.fz_old ⟨hn, ha⟩
      rcases hU.comp i h0 with ⟨g, -⟩ | ⟨ld, g1, g2⟩
      · refine g.trans (Finset.card_le_card fun a hb => ?_)
        exact F.mem_team.2 (hmono _ _ (S₀.mem_team.1 hb))
      · refine absurd ⟨ld, g2.lead, ?_⟩ ha
        rw [(hE.keep i h0).2]; exact (g2.lab i g1.symm).symm

end Ended
end End

/-! ## Phase G in a run -/

/-- The last slot boundary before the end of phase G. -/
def lastSlot (s : ℕ) : ℕ := growSlots s - 1

/-- **All leaders have stopped at the last slot boundary**, and not only at the end of the phase, where
`norm` makes every leader idle.  This is what `GrowEndOk` needs and `Stopped` does not say. -/
def EndRest : Prop :=
  ∀ (n D k : ℕ) (R : Run n D k), Sync R → ∀ s,
    StageInv (snap R (start s)) (2 ^ s) →
    Unified (snap R (start s)) (snap R (slotT s 0)) (2 ^ s) →
    ∀ i, (snap R (slotT s (lastSlot s))).role i = .lead →
      ((snap R (slotT s (lastSlot s))).reg i).mode = .idle

/-- The last slot of a run, if the invariant holds and all leaders have stopped. -/
theorem ended_run (R : Run n D k) (hs : Sync R) (s : ℕ)
    (hU : Unified (snap R (start s)) (snap R (slotT s 0)) (2 ^ s))
    (h : GrowInv (snap R (slotT s 0)) (snap R (slotT s (lastSlot s))) (2 ^ s) (lastSlot s))
    (hI : ∀ i, (snap R (slotT s (lastSlot s))).role i = .lead →
      ((snap R (slotT s (lastSlot s))).reg i).mode = .idle) :
    Ended (snap R (slotT s 0)) (snap R (slotT s (lastSlot s))) (snap R (slotT s (growSlots s))) (2 ^ s)
      (lastSlot s) := by
  have h1 : 0 < lastSlot s ∧ lastSlot s < growSlots s := by
    unfold lastSlot growSlots
    generalize 2 ^ s = N
    omega
  have h2 := last_slot R hs s (lastSlot s) h1.2 h1.1 (still_of_grow h hU.regs h1.1 hI)
  have hG : ∀ t, (snap R t).G = R.G := fun _ => rfl
  refine ⟨h, hU.regs, h1.1, hI, (hG _).trans (hG _).symm, (hG _).trans (hG _).symm, fun i => (h2 i).1, fun i => (h2 i).2, fun i => ?_, snap_ids R _⟩
  have h3 : ∀ t, ((snap R t).reg i).id = R.lab i := fun t => by
    unfold snap; rw [view_id, R.label_eq]; rfl
  rw [h3, h3]

/-- **The clause on the roots at the end of phase G, in a run**, from the same clause at the end of phase U. -/
theorem rootTop_run (R : Run n D k) (hs : Sync R) (s : ℕ)
    (hU : Unified (snap R (start s)) (snap R (slotT s 0)) (2 ^ s))
    (h : GrowInv (snap R (slotT s 0)) (snap R (slotT s (lastSlot s))) (2 ^ s) (lastSlot s))
    (hI : ∀ i, (snap R (slotT s (lastSlot s))).role i = .lead →
      ((snap R (slotT s (lastSlot s))).reg i).mode = .idle)
    (hT : ∀ i, (snap R (slotT s 0)).role i = .stl → ((snap R (slotT s 0)).reg i).rec0.root = true →
      ((snap R (slotT s 0)).reg i).rec0.par = none ∧ ((snap R (slotT s 0)).reg i).rec0.link = none) :
    ∀ i, (snap R (slotT s (growSlots s))).role i = .stl →
      ((snap R (slotT s (growSlots s))).reg i).rec0.root = true →
      ((snap R (slotT s (growSlots s))).reg i).rec0.par = none ∧
        ((snap R (slotT s (growSlots s))).reg i).rec0.link = none :=
  (ended_run R hs s hU h hI).trees.rootTop hT

/-- **`GrowEndOk` from the joint invariant and `EndRest`.** -/
theorem growEndOk_of_rest (hGrow : GrowInvOk) (hRest : EndRest) : GrowEndOk := by
  intro n D k R hs s hI hU _
  have h1 : lastSlot s < growSlots s := by unfold lastSlot growSlots; omega
  have h := ended_run R hs s hU (hGrow n D k R hs s hI hU _ h1) (hRest n D k R hs s hI hU)
  exact h.grown hU (h.trees.forest hU.forest fun _ => active_lead hU)

/-! ## The leaders stop in time -/

/-- **EXPAND with the slot at which the leader settles.**  This is `ExpandOk`, except that a leader that
settles for good does so within the bound for the tour, and not only by the end of the phase. -/
def ExpandBy : Prop :=
  ∀ (n D k : ℕ) (R : Run n D k), Sync R → ∀ s,
    StageInv (snap R (start s)) (2 ^ s) →
    Unified (snap R (start s)) (snap R (slotT s 0)) (2 ^ s) →
    ∀ j i m, ExpandAt (snap R (slotT s j)) (2 ^ s) i m → j + expandCost m ≤ growSlots s →
      ∃ j' ≤ j + expandCost m, (snap R (slotT s j')).role i ≠ .lead ∨
        ∃ m' e, UncoverAt (snap R (slotT s j')) i m' e ∧
          m' ≤ m + (m + 3) / 4 ∧ (e = .quota → m + (m + 3) / 4 ≤ m')

/-- `ExpandBy` gives `ExpandOk`. -/
theorem expandOk_of_by (hGrow : GrowInvOk) (hE : ExpandBy) : ExpandOk := by
  intro n D k R hs s hI hU j i m h hj
  obtain ⟨j', h1, h2 | h2⟩ := hE n D k R hs s hI hU j i m h hj
  · left
    by_cases e : j' = growSlots s
    · rw [← e]; exact h2
    · have h3 : j' < growSlots s := by omega
      exact nonlead_end R hs s j' h3 (growInv_good (hGrow n D k R hs s hI hU j' h3) hU.regs) i h2
  · exact Or.inr ⟨j', h1, h2⟩

section Stop
variable {R : Run n D k} {s : ℕ}

/-- The leader `i` of phase U has settled, or it rests, at some slot boundary before the last one or at it. -/
def StopsBy (R : Run n D k) (s : ℕ) (i : Fin k) : Prop :=
  ∃ j < growSlots s, 0 < j ∧ ((snap R (slotT s j)).role i ≠ .lead ∨
    ∃ e, IdleReg (2 ^ s) (G0 (2 ^ s) + 8 * j) e ((snap R (slotT s j)).reg i))

/-- What has stopped stays so to the last slot boundary. -/
theorem stops_last (hs : Sync R) (hU : Unified (snap R (start s)) (snap R (slotT s 0)) (2 ^ s))
    (h : ∀ j' < growSlots s, GrowInv (snap R (slotT s 0)) (snap R (slotT s j')) (2 ^ s) j') {i : Fin k}
    (hi : StopsBy R s i) (hl : (snap R (slotT s (lastSlot s))).role i = .lead) :
    ((snap R (slotT s (lastSlot s))).reg i).mode = .idle := by
  obtain ⟨j, hj, h0, hi⟩ := hi
  have hL : L0 (2 ^ s) = G0 (2 ^ s) + 8 * growSlots s := by unfold L0 growSlots; omega
  have hg := growInv_good (h j hj) hU.regs
  obtain ⟨d, hd⟩ : ∃ d, 8 * lastSlot s = 8 * j + d := ⟨8 * lastSlot s - 8 * j, by unfold lastSlot; omega⟩
  have hlast : 8 * lastSlot s + 8 = 8 * growSlots s := by unfold lastSlot; omega
  have e : slotT s (lastSlot s) = slotT s j + d := by unfold slotT; omega
  rw [e] at hl ⊢
  rcases hi with hi | ⟨v, hi⟩
  · have key : ∀ d, G0 (2 ^ s) + 8 * j + d < L0 (2 ^ s) → (snap R (slotT s j + d)).role i ≠ .lead := by
      intro d
      induction d with
      | zero => exact fun _ => hi
      | succ d ih =>
        intro hd h1
        exact ih (by omega) ((round_good (snap_round R hs (slotT s j + d)) (good_late R hs s j hg d (by omega))
          (by omega) (by omega) i).2.2.1 h1)
    exact absurd hl (key d (by omega))
  · have key : ∀ d, G0 (2 ^ s) + 8 * j + d < L0 (2 ^ s) →
        IdleReg (2 ^ s) (G0 (2 ^ s) + 8 * j + d) v ((snap R (slotT s j + d)).reg i) := by
      intro d
      induction d with
      | zero => exact fun _ => hi
      | succ d ih =>
        intro hd
        obtain ⟨co, -, h3, -⟩ := (snap_round R hs (slotT s j + d)).step i
        rw [show slotT s j + (d + 1) = slotT s j + d + 1 from rfl, h3]
        unfold outOf
        exact idle_core (N := 2 ^ s) (T := G0 (2 ^ s) + 8 * j + d) (ih (by omega)) (by omega) (by omega) _
    exact (key d (by omega)).2.1

/-- The end of an UNCOVER tour, with its slot (`SyncLinearTours.uncover_stage` gives only the end of the phase). -/
theorem uncover_stops (hs : Sync R) (hU : Unified (snap R (start s)) (snap R (slotT s 0)) (2 ^ s))
    (h : ∀ j' < growSlots s, GrowInv (snap R (slotT s 0)) (snap R (slotT s j')) (2 ^ s) j')
    {j : ℕ} {i : Fin k} {m : ℕ} {e : Ev} (hI : UncoverAt (snap R (slotT s j)) i m e) (he : e ≠ .quota)
    (hj : j + (2 * m + 2) ≤ growSlots s) : StopsBy R s i := by
  have hg := h j (by omega)
  obtain ⟨hm, hA⟩ := atLeft_start (hg.lead i hI.lead) hI hg.apart
  obtain ⟨j', h1, h2, h3⟩ := unc_tour R hs s hU h i e m (2 * m - 2) j (by omega) hI.lead hI.t hI.ev
    (hI.mode.2.elim (fun g => Or.inr ⟨g, hI.mode.1⟩) fun g => Or.inl g.1) hA
  refine ⟨j', by omega, by omega, ?_⟩
  rcases h3 with ⟨g, -⟩ | ⟨g1, -, g3, g4, ⟨g, -⟩ | ⟨-, q1, q2⟩⟩
  · exact Or.inl g
  · exact absurd g he
  · exact Or.inr ⟨e, (idleReg_of_inv (h j' (by omega)) (by omega) g1 g3 g4 q1 q2).1⟩

/-- **Every leader has stopped before the last slot begins** (the count of `SyncLinearDesign.grow_stopped`). -/
theorem grow_stops (hC : CoverOk) (hE : ExpandBy) (hs : Sync R) (hI : StageInv (snap R (start s)) (2 ^ s))
    (hU : Unified (snap R (start s)) (snap R (slotT s 0)) (2 ^ s))
    (h : ∀ j' < growSlots s, GrowInv (snap R (slotT s 0)) (snap R (slotT s j')) (2 ^ s) j') {i : Fin k}
    (hi : (snap R (slotT s 0)).role i = .lead) : StopsBy R s i := by
  have main : ∀ d m j, 2 * 2 ^ s - m ≤ d → IterAt (snap R (slotT s j)) (2 ^ s) j i m →
      j + 111 * (2 * 2 ^ s - m) + 51 * 2 ^ s ≤ growSlots s → StopsBy R s i := by
    intro d
    induction d with
    | zero =>
      intro m j hd h' _
      have h1 := h'.lt
      have h2 := h'.small
      omega
    | succ d ih =>
      intro m j hd h' hj
      have h0 := h'.pos
      have h1 := h'.lt
      have h2 := h'.small
      obtain ⟨j1, hj1, hx⟩ := hC n D k R hs s hI hU j i m h' (by omega)
      obtain ⟨j2, hj2, h3 | ⟨m', e, hu, hm', hq⟩⟩ := hE n D k R hs s hI hU j1 i m hx (by unfold expandCost; omega)
      · unfold expandCost at hj2
        have h4 : j2 ≠ 0 := by rintro rfl; exact h3 hi
        exact ⟨j2, by omega, by omega, Or.inl h3⟩
      · unfold expandCost at hj2
        by_cases he : e = .quota
        · obtain ⟨j3, hj3, h7⟩ := (uncover_stage R hs s hU h j2 i m' e hu (by omega)).1 he
          have h8 := hq he
          have h9 := h7.lt
          have h10 := h7.small
          exact ih m' j3 (by omega) h7 (by omega)
        · exact uncover_stops hs hU h hu he (by omega)
  have h0 := iterAt_zero hU hi
  have := h0.lt
  have := h0.small
  exact main _ _ 0 le_rfl h0 (by unfold growSlots; omega)

end Stop

/-- **`EndRest` from the joint invariant and `ExpandBy`.** -/
theorem endRest_of_expand (hGrow : GrowInvOk) (hE : ExpandBy) : EndRest := by
  intro n D k R hs s hI hU i hi
  have h := hGrow n D k R hs s hI hU
  have h1 : lastSlot s < growSlots s := by unfold lastSlot growSlots; omega
  exact stops_last hs hU h (grow_stops (coverOk_of_grow hGrow) hE hs hI hU h ((h _ h1).leads i hi)) hi

/-- **Obligation 6** from the joint invariant of phase G and the EXPAND tour with its slot. -/
theorem growEndOk_of_expand (hGrow : GrowInvOk) (hE : ExpandBy) : GrowEndOk :=
  growEndOk_of_rest hGrow (endRest_of_expand hGrow hE)

/-- **The obligations 3 to 6 of phase G** from the joint invariant and `ExpandBy`. -/
theorem phaseG_of_expand (hGrow : GrowInvOk) (hE : ExpandBy) :
    CoverOk ∧ ExpandOk ∧ UncoverOk ∧ GrowEndOk :=
  ⟨coverOk_of_grow hGrow, expandOk_of_by hGrow hE, uncoverOk_of_grow hGrow, growEndOk_of_expand hGrow hE⟩

/-! ## `GrowInv` and `Stopped` do not give `Grown` -/

section Gap

/-- A list of nodes and registers of 4 robots on the path of 2 nodes, as a snapshot. -/
def endCfg (c : Cfg) : Snap 2 1 4 where
  G := twoNodes
  pos i := Fin.ofNat 2 (c.getD i (0, {})).1
  reg i := (c.getD i (0, {})).2

/-- The registers of the robots that are with `i`. -/
def endCo (c : Cfg) (i : Fin 4) : List Reg :=
  ((List.finRange 4).filter fun j => decide (j ≠ i ∧ (endCfg c).pos j = (endCfg c).pos i)).map (endCfg c).reg

/-- One synchronous round. -/
def endStep (c : Cfg) : Cfg := (List.finRange 4).map fun i =>
  ((goTo (endCfg c) ((endCfg c).pos i) (outOf (endCfg c) i (endCo c i)).2).val,
    { (outOf (endCfg c) i (endCo c i)).1 with id := ((endCfg c).reg i).id })

theorem endStep_round (c : Cfg) : Round (endCfg c) (endCfg (endStep c)) := by
  have e : ∀ i : Fin 4, (endStep c).getD i (0, {}) =
      ((goTo (endCfg c) ((endCfg c).pos i) (outOf (endCfg c) i (endCo c i)).2).val,
        { (outOf (endCfg c) i (endCo c i)).1 with id := ((endCfg c).reg i).id }) := by
    intro i; simp [endStep, List.getD_eq_getElem?_getD]
  refine ⟨rfl, fun i => ⟨endCo c i, ?_, ?_, ?_⟩⟩
  · refine List.Perm.map _ ((List.perm_ext_iff_of_nodup ((List.nodup_finRange 4).filter _)
      (Finset.nodup_toList _)).2 fun j => ?_)
    simp
  · change ((endStep c).getD i (0, {})).2 = _
    rw [e]
  · change Fin.ofNat 2 ((endStep c).getD i (0, {})).1 = _
    rw [e]
    exact Fin.ofNat_val_eq_self _

/-- Phase U, `N = 2`: a tree of one node with the robots 0, 1, 2 on node 0, and the neutral robot 3 on
node 1; `b` is the register of robot 1. -/
def endOld (T : ℕ) (b : Reg) : Snap 2 1 4 :=
  endCfg [(0, stlReg 0 0 2 T { root := true }), (0, b), (0, freeReg 2 0 2 T), (1, neuReg 3)]

variable {T : ℕ} {b : Reg}

theorem endOld_role (hb : b.role = .free ∨ b.role = .lead) (i : Fin 4) :
    ((endOld T b).role i = .stl ↔ i = 0) ∧ ((endOld T b).role i = .neu ↔ i = 3) := by
  fin_cases i
  · exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun h => (by cases h), fun h => (by cases h)⟩⟩
  · refine ⟨⟨fun h => ?_, fun h => (by cases h)⟩, ⟨fun h => ?_, fun h => (by cases h)⟩⟩ <;>
      (have h : b.role = _ := h; rw [h] at hb; rcases hb with hb | hb <;> cases hb)
  · exact ⟨⟨fun h => (by cases h), fun h => (by cases h)⟩, ⟨fun h => (by cases h), fun h => (by cases h)⟩⟩
  · exact ⟨⟨fun h => (by cases h), fun h => (by cases h)⟩, ⟨fun _ => rfl, fun _ => rfl⟩⟩

theorem endOld_up (hb : b.role = .free ∨ b.role = .lead) (i : Fin 4) (c : Bool)
    (hi : (endOld T b).role i = .stl) : upPort ((endOld T b).reg i) c = none := by
  rw [((endOld_role hb i).1).1 hi]; cases c <;> rfl

theorem endOld_same (hb : b.role = .free ∨ b.role = .lead) (i j : Fin 4) :
    (endOld T b).Same i j ↔ i = j ∨ (i ≠ 3 ∧ j ≠ 3) := by
  constructor
  · intro h
    induction h with
    | refl a => exact Or.inl rfl
    | symm a c _ ih => rcases ih with h | ⟨h, h'⟩; exacts [Or.inl h.symm, Or.inr ⟨h', h⟩]
    | trans a c e _ _ h1 h2 =>
      rcases h1 with rfl | ⟨h1, h1'⟩
      · exact h2
      · rcases h2 with rfl | ⟨h2, h2'⟩
        · exact Or.inr ⟨h1, h1'⟩
        · exact Or.inr ⟨h1, h2'⟩
    | rel a c h =>
      right
      rcases h with ⟨x, h1, -, p, h2, -⟩ | ⟨h1, h2, -⟩
      · rw [endOld_up hb a x h1] at h2; cases h2
      · refine ⟨fun g => ?_, fun g => ?_⟩
        · rw [((endOld_role hb a).2).2 g] at h1; rcases h1 with h1 | h1 <;> cases h1
        · rw [((endOld_role hb c).2).2 g] at h2; cases h2
  · have key : ∀ i : Fin 4, i ≠ 3 → (endOld T b).Same i 0 := by
      intro i hi
      by_cases h0 : i = 0
      · rw [h0]; exact Snap.Same.refl _
      · refine .rel _ _ (Or.inr ⟨?_, rfl, ?_⟩)
        · fin_cases i
          · exact absurd rfl h0
          · exact hb
          · exact Or.inl rfl
          · exact absurd rfl hi
        · fin_cases i
          · rfl
          · rfl
          · rfl
          · exact absurd rfl hi
    rintro (rfl | ⟨h1, h2⟩)
    · exact Snap.Same.refl _
    · exact (key i h1).trans (key j h2).symm

theorem endOld_team (hb : b.role = .free ∨ b.role = .lead) {i : Fin 4} (hi : i ≠ 3) :
    ((endOld T b).team i).card = 3 ∧ (endOld T b).settled i = {0} := by
  have h : (endOld T b).team i = {0, 1, 2} := by
    ext j
    rw [Snap.mem_team, endOld_same hb]
    revert i j; decide
  refine ⟨by rw [h]; rfl, ?_⟩
  ext j
  unfold Snap.settled
  rw [h, Finset.mem_filter, (endOld_role hb j).1, Finset.mem_singleton]
  exact ⟨fun g => g.2, fun g => ⟨by rw [g]; decide, g⟩⟩

theorem endOld_forest (hb : b.role = .free ∨ b.role = .lead) (hl : b.lab = 0) : (endOld T b).Forest := by
  have hn : ∀ {i}, (endOld T b).role i ≠ .neu → i ≠ 3 := fun h g => h (((endOld_role hb _).2).2 g)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j hij hi hj
    rw [(endOld_role hb i).1, (endOld_role hb i).2] at hi
    rw [(endOld_role hb j).1, (endOld_role hb j).2] at hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact absurd rfl hij
    · exact fun h => by cases h
    · exact fun h => by cases h
    · exact absurd rfl hij
  · intro i hi
    refine ⟨0, rfl, ?_⟩
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rcases hi with hi | hi <;> cases hi
  · exact fun i c hi h => absurd (endOld_up hb i c hi) h
  · intro j hj
    refine ⟨[], List.nodup_nil, fun x => ⟨fun h => (by cases h), ?_⟩, ?_⟩
    · rintro ⟨h1, -, p, h2, -⟩
      rw [endOld_up hb x.1 x.2 h1] at h2; cases h2
    · rw [((endOld_role hb j).1).1 hj]; rfl
  · intro i hi
    have h1 : (endOld T b).edges i = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
      simp only [Snap.edges, Finset.mem_filter] at hx
      obtain ⟨-, -, h2, h3⟩ := hx
      exact h3 (endOld_up hb _ _ h2)
    rw [h1, (endOld_team hb (hn hi)).2]; rfl
  · intro i hi
    refine ⟨0, ⟨(endOld_same hb i 0).2 (Or.inr ⟨hn hi, by decide⟩), rfl, rfl⟩, fun j hj => ?_⟩
    exact ((endOld_role hb j).1).1 hj.2.1
  · intro i hi
    refine ⟨0, (endOld_same hb i 0).2 (Or.inr ⟨hn hi, by decide⟩), ?_⟩
    fin_cases i
    · rfl
    · exact hl.symm
    · rfl
    · exact absurd rfl (hn hi)
  · intro i hi _
    rw [((endOld_role hb i).1).1 hi]; exact ⟨rfl, rfl⟩

/-- The start of the stage. -/
def endStart : Snap 2 1 4 := endOld 0 (freeReg 1 0 2 0)

/-- The end of phase U: robot 1 leads. -/
def endUni : Snap 2 1 4 := endOld (G0 2) (leadReg 1 0 2 (G0 2) 3 1 .no)

theorem endStart_inv : StageInv endStart 2 := by
  refine ⟨endOld_forest (Or.inl rfl) rfl, fun i => ?_, fun i hi => ?_⟩
  · fin_cases i
    · exact Or.inr (Or.inl ⟨0, _, rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨0, rfl⟩)
    · exact Or.inr (Or.inr ⟨0, rfl⟩)
    · exact Or.inl rfl
  · unfold endStart
    rw [(endOld_team (Or.inl rfl) ?_).1]
    · decide
    · rintro rfl; cases hi

theorem endUni_unified : Unified endStart endUni 2 := by
  have hb : (leadReg 1 0 2 (G0 2) 3 1 .no).role = .free ∨ (leadReg 1 0 2 (G0 2) 3 1 .no).role = .lead := Or.inr rfl
  have hn : ∀ {i}, endUni.role i ≠ .neu → i ≠ 3 := fun h g => h (((endOld_role hb _).2).2 g)
  have hl : ∀ {i}, endUni.role i = .lead → i = 1 := by
    intro i hi; fin_cases i
    · cases hi
    · rfl
    · cases hi
    · cases hi
  have hs : ∀ i j, endUni.Same i j ↔ i = j ∨ (i ≠ 3 ∧ j ≠ 3) := endOld_same hb
  refine ⟨endOld_forest hb rfl, fun i => ?_, fun i j _ => (hs i j).trans (endOld_same (Or.inl rfl) i j).symm,
    fun i hi => by rw [hl hi]; rfl, fun i hi => Or.inr ⟨1, (hs i 1).2 (Or.inr ⟨hn hi, by decide⟩), rfl,
      fun j _ hj => hl hj, fun j hj => ?_, fun j hj => ?_, ⟨0, (hs 1 0).2 (Or.inr (by decide)), rfl, rfl, fun j hj _ => ?_⟩, ?_⟩,
    fun i hi => ?_, fun i hi => ?_⟩
  · fin_cases i
    · exact Or.inr (Or.inl ⟨0, _, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨0, 3, 1, .no, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨0, rfl⟩))
    · exact Or.inl rfl
  · fin_cases j <;> rfl
  · fin_cases j <;> rfl
  · have := (hs 1 j).1 hj
    fin_cases j
    · rfl
    · rfl
    · rfl
    · rcases this with h | h
      · cases h
      · exact absurd rfl h.2
  · unfold endUni; rw [(endOld_team hb (by decide)).1]; decide
  · rw [hl hi]
    unfold endUni
    rw [(endOld_team hb (by decide)).1, (endOld_team hb (by decide)).2]; exact ⟨rfl, rfl⟩
  · rw [((endOld_role hb i).1).1 hi]; rfl

/-- The last slot boundary: the tree has taken node 1 and robot 3, robot 0 covers both nodes, and the
leader, with the event `big`, only begins the UNCOVER tour. -/
def endLate : Cfg :=
  [(0, { stlReg 0 0 2 (G0 2 + 8 * 639) { root := true, kid := some 0 } with
      two := true, trip := 2, plen := 1, rec1 := { par := some 0 } }),
   (0, { leadReg 1 0 2 (G0 2 + 8 * 639) 4 2 .big with mode := .uncover, carry := true }),
   (0, freeReg 2 0 2 (G0 2 + 8 * 639)), (0, freeReg 3 0 2 (G0 2 + 8 * 639))]

/-- The tree of `endLate`. -/
def endTau : Kids (Site 4) := .node (0, false) (.node (0, true) .nil .nil) .nil

theorem endLate_own (x : Site 4) : OwnSite (endCfg endLate) 0 x ↔ x = (0, false) ∨ x = (0, true) := by
  revert x; unfold OwnSite IsSite Snap.role; decide +kernel

theorem endLate_lead : LeadInv (endCfg endLate) 2 639 1 := by
  have hs : ∀ x, x ∈ endTau.sites ↔ x = (0, false) ∨ x = (0, true) := by
    intro x; simp [endTau, Kids.sites]
  refine ⟨0, (0, false), (0, false), endTau, (endLate_own _).2 (Or.inl rfl), rfl, rfl,
    ⟨⟨_, rfl, 0, 0, 1, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
      fun x hx hr => ?_, fun x => (hs x).trans (endLate_own x).symm, by decide, fun x hx => ?_, fun h => (by cases h),
      fun _ x hx => ?_⟩, rfl, ?_, ⟨by decide, by decide⟩, ?_⟩
  · rcases (endLate_own x).1 hx with rfl | rfl
    · rfl
    · cases hr
  · rcases (endLate_own x).1 hx with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · rcases (endLate_own x).1 hx with rfl | rfl <;> rfl
  · rw [Finset.filter_true_of_mem (by unfold Snap.role; decide +kernel)]; rfl
  · refine ⟨?_, rfl, rfl, by decide, [], ⟨(0, false), 0, none⟩, _, rfl, rfl, ⟨rfl, rfl, fun h => absurd rfl h⟩,
      fun z hz => (by cases hz)⟩
    unfold Resting Mate; decide +kernel

theorem endLate_grow : GrowInv endUni (endCfg endLate) 2 639 := by
  have hact : Active endUni 0 := ⟨1, rfl, rfl⟩
  have hlab : ∀ i, ((endCfg endLate).reg i).lab = 0 := by decide +kernel
  have hrole : ∀ i, (endCfg endLate).role i ≠ .neu := by unfold Snap.role; decide +kernel
  have hlead : ∀ i, (endCfg endLate).role i = .lead → i = 1 := by unfold Snap.role; decide +kernel
  refine ⟨by unfold Snap.role; decide +kernel, ?_, ?_, fun i h => absurd h (hrole i), fun i h => absurd h (hrole i),
    by unfold Snap.role; decide +kernel, by unfold Snap.role; decide +kernel, by unfold Snap.role; decide +kernel,
    fun i _ _ => by rw [hlab]; exact hact, fun i _ h => absurd (by rw [hlab]; exact hact) h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold IsSite Snap.role; decide +kernel
  · unfold IsSite Snap.role; decide +kernel
  · intro i hi
    have : i = 0 := ((endOld_role (Or.inr rfl) i).1).1 hi
    subst this
    exact ⟨(0, false), (endLate_own _).2 (Or.inl rfl), rfl⟩
  · intro i hi
    have : i = 3 := ((endOld_role (Or.inr rfl) i).2).1 hi
    subst this
    exact Or.inr ⟨(0, true), ((endLate_own _).2 (Or.inr rfl)).1, by decide +kernel⟩
  · intro i hi; rw [hlead i hi]; rfl
  · intro i hi; rw [hlead i hi]; exact endLate_lead
  · intro i hi; rw [hlead i hi]; exact Or.inr rfl
  · intro i hi _; rw [hlead i hi]; rfl
  · rintro l ⟨i, h1, h2⟩ h
    have : l = 0 := by
      rw [← h2]; clear h2; revert i; decide +kernel
    exact absurd (this ▸ hlab 1) (by rw [this]; exact fun g => h 1 rfl (this ▸ hlab 1))

/-- **`GrowInv` at the last slot boundary and `Stopped` at the end of the phase do not give `Grown`.**
The stage starts with `StageInv`, phase U ends with `Unified`, `GrowInv` and `WaitOk` hold at the last slot
boundary of phase G for `N = 2`, and after the 8 rounds of the last slot every leader is `Stopped`; but the
leader stands on a node without a settled robot.  The snapshots are not claimed to occur in a run. -/
theorem gap_last : ∃ (S₁ S₀ : Snap 2 1 4) (sn : ℕ → Snap 2 1 4),
    StageInv S₁ (2 ^ 1) ∧ Unified S₁ S₀ (2 ^ 1) ∧ GrowInv S₀ (sn 0) (2 ^ 1) (lastSlot 1) ∧ WaitOk (sn 0) ∧
      (∀ t, Round (sn t) (sn (t + 1))) ∧ (∀ i, S₀.role i = .lead → Stopped (sn 8) i) ∧
      ¬ (sn 8).Forest ∧ ¬ Grown S₀ (sn 8) (2 ^ 1) := by
  have h8 : ¬ (endCfg (endStep^[8] endLate)).Forest := by
    intro h
    obtain ⟨j, h1, h2⟩ := h.home 1 (by unfold Snap.role; decide +kernel)
    revert j; unfold Snap.role; decide +kernel
  refine ⟨endStart, endUni, fun t => endCfg (endStep^[t] endLate), endStart_inv, endUni_unified, endLate_grow, ?_,
    fun t => ?_, ?_, h8, fun h => h8 h.forest⟩
  · unfold WaitOk WaitReg Snap.role; decide +kernel
  · change Round _ (endCfg (endStep^[t + 1] endLate))
    rw [Function.iterate_succ_apply']
    exact endStep_round _
  · unfold Stopped Snap.role; decide +kernel

end Gap

end MobilityMatters.Survey.Dispersion.SyncLinearEnd
