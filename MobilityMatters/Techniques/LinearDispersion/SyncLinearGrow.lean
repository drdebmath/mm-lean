module

public import MobilityMatters.Techniques.LinearDispersion.SyncLinearPhases

@[expose] public section

/-!
# The staged rule of `SyncLinearDesign`: one slot of phase G, modes RET and UNCOVER (hub task 7610)

The growth phase (phase G) of the rule `slRule`, **our own completion of [Kshemkalyani2025Almost] §8.1
p. 21 (Theorem 8.1; merging idea p. 20), never the printed algorithm**.  `SyncLinearPhases` defines the
joint invariant `GrowInv` of all trees at a slot boundary and states `GrowInvOk`: it holds at every slot
boundary of phase G.  This file proves a **part of the induction step** of `GrowInvOk`: the slots in which
every leader is in the mode RET or UNCOVER or has stopped.  A slot has 8 rounds.

## Status

| source | Lean name | hypotheses | status |
|---|---|---|---|
| our completion, one round of a run | `snap_round` | `Sync R` | PROVED |
| registers of phase G, one round, **all modes** | `round_good` | `Round S S'`; `Good N T` for every robot; `G0 N ≤ T`, `T + 1 < L0 N` | PROVED |
| the same over a slot: identifiers, labels, leaders | `slot_hist` | `SlotRun` | PROVED |
| the tour of a tree, entry by entry | `tour_next`, `tour_parent`, `tour_root`, `tour_all` | `TreeInv` with no pending claim | PROVED |
| the tree after a change of the settled robot at a site | `treeInv_moved`, `moved_swap` | `Moved` and the same graph (and foreign nodes stay foreign, if the event is `meet`); the registers before and after | PROVED |
| RET below the root, one slot | `ret_next` | `SlotRun`, `TreeOk`, `LeadInv`, `carry = true`, `ok = 0`, mode RET, `dep ≠ 0` | PROVED |
| UNCOVER, and RET at the root, one slot | `unc_next` | the same with mode UNCOVER, or RET and `dep = 0` | PROVED |
| a stopped leader, one slot | `idle_next` | the same with mode IDLE, `T₀ ≠ G0 N`, `0 < j` | PROVED |
| a tree without a leader, one slot | `calm_slot` | `SlotRun`, `CalmOk` | PROVED |
| the joint step from the steps of the trees, **any modes** | `growInv_step` | `SlotRun`, `GrowInv` at `j`, `PhaseReg` at the end of phase U, and `TreeNext` for every leader | PROVED (CONDITIONAL: `TreeNext` for every leader) |
| the induction step of `GrowInvOk` for these modes | `growInv_light` | `Sync R`, `Unified`, `j + 1 < growSlots s`, `GrowInv` at `j`, and `Light` for every leader | PROVED (CONDITIONAL: every leader is in the mode RET or UNCOVER, or has stopped) |
| the step of COVER | in `SyncLinearCover` | | PROVED there |
| the step of EXPAND | in `SyncLinearExpand` | | PROVED there for the slots without a claimed or foreign node; the claimed and foreign slots are PROVED in `SyncLinearClaim` (`every_step`, `growInv_next`) |
| `GrowInv` at `j = 0` from `Unified` | `SyncLinearTours.growInv_start` | `Sync R`; `StageInv` at the start of the stage | PROVED there |
| `GrowInvOk`; `CoverOk`, `ExpandOk`, `UncoverOk`, `GrowEndOk` | `SyncLinearClaim.growInvOk`, `SyncLinearClaim.coverOk`, `SyncLinearClaim.uncoverOk`; `SyncLinearSettle.expandOk`, `SyncLinearSettle.growEndOk` | | PROVED there |

No survey row follows from this file.

## What is left of `GrowInvOk`

`growInv_step` reduces a slot to one statement for each tree, `TreeNext`.  It is proved here for RET,
UNCOVER and stopped leaders.  Left were, when this file was written (see the table for what is proved since),

* **COVER** (and a leader that is idle at `j = 0`, which starts COVER in that slot);
* **EXPAND**, with the probes and the claims.  `TreeNext` says that a tree keeps its sites and its robots.
  So it can serve only for the slots of EXPAND that change no record and add no node (the probes); for a
  claim, `growInv_step` needs a weaker form in which a record changes and the tree grows;
* **the base case**: the tree `Kids` of the first slot has to be built from `Unified`.

`TreeNext` is also not what COVER gives: there a robot that covers one node begins to cover two, which adds
a second home.  The register lemmas (`round_good`) and the lemmas for the settled and unsettled robots
(`mid_stl`, `mid_step`, `mid_free_end`) do not depend on the mode of the leader.

## The argument

* A round changes a register only by `core`; `Good` lists the registers of phase G by role, and
  `round_good` checks each branch.
* In a slot, a coverer goes from its first home to the second and back (`midPos`), so the leader reads the
  record of its node in round 0 (first home) or in round 4 (second home): `slot_first`, `slot_to5`.
* UNCOVER at a second home: the least unsettled robot settles there and the coverer keeps its first home
  (`slot_hit`).  The two sites change their names, nothing else: `Moved` with `swap`.
* If there is no unsettled robot, the leader settles.  Then the numbers of robots and of sites agree
  (`crew_le`), so this was the last second home and the tree is finished (`settled_next`).
* At the end of the tour no second home is left.  A leader that is not settled then has more robots than
  sites (`crew_ge`), so its event is not `full`.

Import closure: 39 files (that of `SyncLinearPhases`, 38, and this file).

Moved from `Survey/Dispersion/SyncLinearGrow.lean` (hub task 445), names and namespace unchanged: dispersion and
leader election both use it.
-/

set_option linter.unusedSimpArgs false

namespace MobilityMatters.Survey.Dispersion.SyncLinearGrow

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.SyncLinearDesign
open MobilityMatters.Survey.Dispersion.SyncLinearPhases
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule (toAct)

variable {n D k : ℕ}


/-- The node reached from `v` by an optional port; an invalid number means staying. -/
def goTo (S : Snap n D k) (v : Fin n) : Option ℕ → Fin n
  | none => v
  | some p => if h : p < D then S.G.nbr v ⟨p, h⟩ else v

theorem goTo_hop {S : Snap n D k} {v u : Fin n} {p : ℕ} (h : S.hop v p = some u) :
    goTo S v (some p) = u := by
  unfold Snap.hop at h
  unfold goTo
  split at h
  · rename_i hp
    simp only [hp, dite_true]
    split at h
    · exact Option.some.inj h
    · cases h
  · cases h

/-- `co` lists the registers of the robots that are with `i`. -/
def CoOf (S : Snap n D k) (i : Fin k) (co : List Reg) : Prop :=
  co.Perm ((Finset.univ.filter fun j => j ≠ i ∧ S.pos j = S.pos i).toList.map S.reg)

theorem CoOf.mem {S : Snap n D k} {i : Fin k} {co : List Reg} (h : CoOf S i co) {b : Reg} :
    b ∈ co ↔ ∃ j, j ≠ i ∧ S.pos j = S.pos i ∧ S.reg j = b := by
  rw [h.mem_iff]
  simp [and_assoc]

/-- What `i` computes, from the list `co`. -/
def outOf (S : Snap n D k) (i : Fin k) (co : List Reg) : Out :=
  core (S.G.degree (S.pos i)) (revN (S.G.rev (S.pos i))) (S.reg i) co

/-- One synchronous round between two snapshots. -/
structure Round (S S' : Snap n D k) : Prop where
  graph : S'.G = S.G
  step : ∀ i, ∃ co, CoOf S i co ∧ S'.reg i = { (outOf S i co).1 with id := (S.reg i).id } ∧
    S'.pos i = goTo S (S.pos i) (outOf S i co).2

theorem view_store_id {D : ℕ} (own : AMem 1 D) (x : Reg) :
    view { store own x with label := own.label } = { x with id := (view own).id } := by
  rw [view_id]
  simp only [view, store, decode_encode]

theorem stepTo_goTo (S : Snap n D k) (v : Fin n) (o : Option ℕ) :
    stepTo S.G v (toAct D o) = goTo S v o := by
  cases o with
  | none => rfl
  | some p =>
    unfold toAct goTo
    by_cases h : p < D
    · simp only [h, dite_true]; rfl
    · simp only [h, dite_false]; rfl

theorem snap_round (R : Run n D k) (hs : Sync R) (t : ℕ) : Round (snap R t) (snap R (t + 1)) := by
  refine ⟨rfl, fun i => ?_⟩
  refine ⟨views (coLights (R.pos t) (R.lt t) i), ?_, ?_⟩
  · rw [CoOf, ← Multiset.coe_eq_coe, ← Multiset.map_coe, Finset.coe_toList]
    unfold views coLights
    rw [← Multiset.map_coe, Multiset.sort_eq, Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun j _ => unkey_key _
  · obtain ⟨hp, hl⟩ := R.hact t i (by rw [hs]; trivial)
    have e : slRule D (R.G.degree (R.pos t i)) (R.G.rev (R.pos t i)) (R.lt t i)
        (coLights (R.pos t) (R.lt t) i) =
        (store (R.lt t i) (outOf (snap R t) i (views (coLights (R.pos t) (R.lt t) i))).1,
          toAct D (outOf (snap R t) i (views (coLights (R.pos t) (R.lt t) i))).2) := rfl
    rw [e] at hp hl
    clear e
    generalize outOf (snap R t) i (views (coLights (R.pos t) (R.lt t) i)) = x at hp hl ⊢
    constructor
    · change view (R.lt (t + 1) i) = { x.1 with id := (view (R.lt t i)).id }
      rw [hl]
      exact view_store_id _ _
    · exact hp.trans (stepTo_goTo (snap R t) _ _)

/-! ## One round of phase G keeps clock, label and role -/

/-- The commands of phase G. -/
def gCmd : Cmd → Bool
  | .no | .pair | .setf | .door | .take | .unpair => true
  | _ => false

/-- The modes of a leader in phase G. -/
def gMode : Mode → Bool
  | .idle | .cover | .expand | .ret | .uncover => true
  | _ => false

/-- A leader of phase G with label `l`, size `N` and clock `T`. -/
def LL (l N T : ℕ) (a : Reg) : Prop :=
  a.lab = l ∧ a.N = N ∧ a.T = T ∧ a.fresh = false ∧ a.walk = false ∧ a.role = .lead ∧
    a.carry = true ∧ gCmd a.cmd = true ∧ gMode a.mode = true

/-- A settled robot of phase G. -/
def LS (l N T : ℕ) (a : Reg) : Prop :=
  a.lab = l ∧ a.N = N ∧ a.T = T ∧ a.fresh = false ∧ a.walk = false ∧ a.role = .stl ∧
    (a.cmd = .no ∨ a.cmd = .unpair)

/-- An unsettled robot of phase G. -/
def LF (l N T : ℕ) (a : Reg) : Prop :=
  a.lab = l ∧ a.N = N ∧ a.T = T ∧ a.fresh = false ∧ a.walk = false ∧ a.role = .free ∧ a.cmd = .no

/-- A leader, or a robot that has just settled. -/
def LG (l N T : ℕ) (a : Reg) : Prop := LL l N T a ∨ LS l N T a

section
variable {l N T : ℕ} {a : Reg} {co : List Reg} {r : ℕ}

theorem tourStep_ll (h : LL l N T a) (R : NodeRec) {b : Reg} (hb : tourStep a R = some b) :
    LL l N T b := by
  unfold tourStep at hb
  split at hb
  · cases hb; simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]
  · split at hb
    · cases hb
    · cases hb; simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]

theorem event_ll (h : LL l N T a) (e : Ev) : LL l N T (event a e) := by
  unfold event; split <;> simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]

theorem endCover_ll (h : LL l N T a) : LL l N T (endCover a) := by
  unfold endCover; simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]

theorem claimAway_lg (h : LL l N T a) : LG l N T (claimAway a co r) := by
  unfold claimAway
  dsimp only
  repeat' split
  all_goals simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]

theorem claimBack_ll (h : LL l N T a) : LL l N T (claimBack a) := by
  unfold claimBack
  dsimp only
  repeat' split
  all_goals first | (refine event_ll ?_ _; simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]) | simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]

theorem coverStep_ll (h : LL l N T a) : LL l N T (coverStep a co r) := by
  unfold coverStep
  dsimp only
  repeat' split
  all_goals first
    | exact h
    | (rename_i hb; refine tourStep_ll ?_ _ hb; split <;> simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode])
    | (refine endCover_ll ?_; simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode])
    | simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]

theorem expandStep_ll {deg : ℕ} {rv : ℕ → ℕ} (h : LL l N T a) :
    LL l N T (expandStep deg rv a co r) := by
  have h1 : LL l N T (expandDecide deg rv a co) := by
    unfold expandDecide
    dsimp only
    repeat' split
    all_goals simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]
  unfold expandStep
  split
  · exact h
  · have h2 : LL l N T (if a.probe == 3 then expandDecide deg rv a co else a) := by
      split <;> assumption
    generalize (if a.probe == 3 then expandDecide deg rv a co else a) = c at h2
    dsimp only
    repeat' split
    all_goals first
      | exact h2
      | (refine event_ll ?_ _; simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode])

theorem uncoverStep_lg (h : LL l N T a) : LG l N T (uncoverStep a co r) := by
  unfold uncoverStep
  dsimp only
  split
  · exact Or.inl h
  · split
    · simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]
    · split
      · rename_i hb; refine Or.inl (tourStep_ll ?_ _ hb); split <;> simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]
      · split <;> split <;> simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]

theorem retStep_lg (h : LL l N T a) : LG l N T (retStep a co r) := by
  unfold retStep
  dsimp only
  repeat' split
  · refine uncoverStep_lg ?_; simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]
  · exact Or.inl h
  · simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]

/-- A leader; at the first round of the phase it need not carry its robots yet. -/
def LL0 (l N T : ℕ) (a : Reg) : Prop :=
  LL l N T a ∨ (T = G0 N ∧ a.mode = .idle ∧ a.probe = 0 ∧ LL l N T { a with carry := true })

/-- **The register invariant of phase G**, for every robot, in every round. -/
def Good (N T : ℕ) (a : Reg) : Prop :=
  a = neuReg a.id ∨ LS a.lab N T a ∨ LF a.lab N T a ∨ LL0 a.lab N T a

theorem leadStart_ll (h : LL0 l N T a) (hT : T < L0 N) : LL l N T (leadStart a) := by
  have h2 : ¬ T = L0 N := by omega
  unfold leadStart
  rcases h with h | ⟨h1, h3, h4, h⟩
  · split
    · simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]
    · split
      · simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]
      · exact h
  · rw [ite_eq_left (by simp_all [LL])]
    simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]

theorem prober_ll (h : LL l N T a) : LL l N T (prober a co r).1 := by
  unfold prober; repeat' split
  all_goals simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]

theorem startProbe_ll {deg p : ℕ} {rv : ℕ → ℕ} (h : LL l N T a) :
    LL l N T (startProbe deg rv a p).1 := by
  unfold startProbe; split <;> simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]

theorem linkStep_idle {rv : ℕ → ℕ} (h : gMode a.mode = true) (h1 : a.mode ≠ .cover)
    (h2 : a.mode ≠ .expand) (h3 : a.mode ≠ .ret) (h4 : a.mode ≠ .uncover) :
    linkStep rv a co r = a := by
  cases hm : a.mode <;> simp_all [gMode, linkStep]

theorem leader_lg {deg : ℕ} {rv : ℕ → ℕ} (h : LL0 l N T a) (hT : T < L0 N) (hr : r = T % 8) :
    LG l N T (leader deg rv a co r).1 := by
  have hG : G0 N % 8 = 0 := by unfold G0; omega
  have hs := leadStart_ll h hT
  have h7 : (a.probe = 2 ∨ r = 7) → LL l N T a := by
    rcases h with h | ⟨h1, h3, h4, h⟩
    · exact fun _ => h
    · rintro (h5 | h5) <;> omega
  unfold leader
  split
  · exact Or.inl (prober_ll (h7 (Or.inl (by simp_all))))
  · split
    · have h := h7 (Or.inr (by simp_all))
      left
      split
      · refine startProbe_ll ?_; simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]
      · dsimp only
        repeat' split
        all_goals simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]
    · dsimp only
      generalize leadStart a = c at hs
      split
      · exact claimAway_lg hs
      · split
        · split
          · exact Or.inl hs
          · refine Or.inl (claimBack_ll ?_); simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]
        · split
          · exact Or.inl (coverStep_ll hs)
          · exact Or.inl (expandStep_ll hs)
          · exact retStep_lg hs
          · exact uncoverStep_lg hs
          · left; rw [linkStep_idle hs.2.2.2.2.2.2.2.2] <;> assumption

theorem applyCmd_ls {b : Reg} (h : LS l N T a) (hb : gCmd b.cmd = true) :
    LS l N T (applyCmd a b) := by
  unfold applyCmd setRec
  cases hc : b.cmd <;> simp_all [gCmd] <;> repeat' split
  all_goals simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]

theorem settlerRest_ok (h : LS l N T a) :
    LS l N T (settlerRest a co r).1 ∨ LF l N T (settlerRest a co r).1 := by
  unfold settlerRest
  dsimp only
  split
  · right; simp_all [LS, LF, freeReg]
  · left; split <;> simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]

theorem good_cmd {b : Reg} (h : Good N T b) : gCmd b.cmd = true ∧ b.walk = false := by
  rcases h with h | h | h | h | ⟨-, -, -, h⟩
  · rw [h]; exact ⟨rfl, rfl⟩
  · obtain ⟨-, -, -, -, h1, -, h2 | h2⟩ := h <;> rw [h2] <;> exact ⟨rfl, h1⟩
  · obtain ⟨-, -, -, -, h1, -, h2⟩ := h; rw [h2]; exact ⟨rfl, h1⟩
  · exact ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.1⟩
  · exact ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.1⟩

theorem settlerTwo_ok (h : LS l N T a) (hco : ∀ b ∈ co, Good N T b) :
    LS l N T (settlerTwo a co r).1 := by
  unfold settlerTwo
  extract_lets c d
  have h2 : LS l N T c := by
    unfold c
    split
    · exact h
    · split
      · rename_i b hb
        split
        · split <;> exact h
        · exact applyCmd_ls h (good_cmd (hco b (List.mem_of_find?_eq_some hb))).1
      · exact h
  clear_value c
  have h3 : LS l N T d := by
    unfold d
    split
    · split <;> exact h2
    · exact h2
  clear_value d
  repeat' split
  all_goals exact h3

theorem settlerOne_ok (h : LS l N T a) (hco : ∀ b ∈ co, Good N T b) :
    LS l N T (settlerOne a co r).1 ∨ LF l N T (settlerOne a co r).1 := by
  unfold settlerOne
  split
  · rename_i b hb
    have h1 := applyCmd_ls h (good_cmd (hco b (List.mem_of_find?_eq_some hb))).1
    split
    · exact Or.inl h
    · dsimp only
      split
      · exact Or.inl h1
      · exact settlerRest_ok h1
  · exact settlerRest_ok h

theorem settler_ok (h : LS l N T a) (hco : ∀ b ∈ co, Good N T b) :
    LS l N T (settler a co r).1 ∨ LF l N T (settler a co r).1 := by
  have key : LS l N T (if a.two || a.trip != 0 then settlerTwo a co r else settlerOne a co r).1 ∨
      LF l N T (if a.two || a.trip != 0 then settlerTwo a co r else settlerOne a co r).1 := by
    split
    · exact Or.inl (settlerTwo_ok h hco)
    · exact settlerOne_ok h hco
  unfold settler
  dsimp only
  generalize (if (a.two || a.trip != 0) = true then _ else _ : Out) = x at key
  split
  · rcases key with ⟨g1, g2, g3, g4, g5, g6, -⟩ | ⟨g1, g2, g3, g4, g5, g6, -⟩
    · exact Or.inl ⟨g1, g2, g3, g4, g5, g6, Or.inl rfl⟩
    · exact Or.inr ⟨g1, g2, g3, g4, g5, g6, rfl⟩
  · exact key

theorem freeStep_ok {deg : ℕ} {rv : ℕ → ℕ} (h : LF l N T a) (hco : ∀ b ∈ co, Good N T b) :
    LS l N T (freeStep deg rv a co r).1 ∨ LF l N T (freeStep deg rv a co r).1 := by
  unfold freeStep
  split
  · right; repeat' split
    all_goals simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]
  · split
    · right; unfold prober; repeat' split
      all_goals simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]
    · split
      · rename_i b hb
        exfalso
        split at hb
        · have h1 := (good_cmd (hco b (List.mem_of_find?_eq_some hb))).2
          have h2 := List.find?_some hb
          simp [h1] at h2
        · cases hb
      · split
        · exact Or.inr h
        · rename_i b hb
          rw [ite_eq_right (by simp [(good_cmd (hco b (List.mem_of_find?_eq_some hb))).2])]
          unfold follow startProbe
          dsimp only
          repeat' split
          all_goals first | (right; simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]; done) | (left; simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode])

theorem tick_eq (h1 : G0 a.N ≤ a.T) (h2 : a.T + 1 < L0 a.N) : tick a = { a with T := a.T + 1 } := by
  have h3 : L0 a.N < SyncLinearDesign.LE a.N := by
    unfold SyncLinearDesign.LE L2 L1; omega
  unfold tick
  dsimp only
  rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega)]

theorem G0_pos (N : ℕ) : 0 < G0 N := by unfold G0; omega

theorem core_lead {deg : ℕ} {rv : ℕ → ℕ} (h : LL0 l N T a) (h1 : G0 N ≤ T) (h2 : T + 1 < L0 N) :
    core deg rv a co = ({ (leader deg rv a co (T % 8)).1 with T := T + 1 },
      (leader deg rv a co (T % 8)).2) := by
  have h0 : a.fresh = false ∧ a.role = .lead ∧ a.T = T := by
    rcases h with h | ⟨-, -, -, h⟩ <;> exact ⟨h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.1⟩
  have h3 := leader_lg (deg := deg) (rv := rv) (co := co) h (by omega) rfl
  have h4 : ∀ x : Reg, LG l N T x → x.role ≠ .neu ∧ tick x = { x with T := T + 1 } := by
    rintro x (h | h)
    · refine ⟨by rw [h.2.2.2.2.2.1]; decide, ?_⟩
      rw [tick_eq] <;> rw [h.2.1, h.2.2.1] <;> assumption
    · refine ⟨by rw [h.2.2.2.2.2.1]; decide, ?_⟩
      rw [tick_eq] <;> rw [h.2.1, h.2.2.1] <;> assumption
  have h5 := G0_pos N
  unfold core
  simp only [h0.1, h0.2.1, h0.2.2, Bool.false_eq_true, ite_false, reduceCtorEq, beq_iff_eq,
    Bool.and_false, Bool.false_and, decide_false, show (Role.lead == Role.stl) = false from rfl]
  rw [ite_eq_right (h4 _ h3).1, (h4 _ h3).2]

theorem core_free {deg : ℕ} {rv : ℕ → ℕ} (h : LF l N T a) (hco : ∀ b ∈ co, Good N T b)
    (h1 : G0 N ≤ T) (h2 : T + 1 < L0 N) :
    core deg rv a co = ({ (freeStep deg rv a co (T % 8)).1 with T := T + 1 },
      (freeStep deg rv a co (T % 8)).2) := by
  have h3 := freeStep_ok (deg := deg) (rv := rv) (r := T % 8) h hco
  have h4 : ∀ x : Reg, (LS l N T x ∨ LF l N T x) → x.role ≠ .neu ∧ tick x = { x with T := T + 1 } := by
    rintro x (h | h)
    · refine ⟨by rw [h.2.2.2.2.2.1]; decide, ?_⟩
      rw [tick_eq] <;> rw [h.2.1, h.2.2.1] <;> assumption
    · refine ⟨by rw [h.2.2.2.2.2.1]; decide, ?_⟩
      rw [tick_eq] <;> rw [h.2.1, h.2.2.1] <;> assumption
  unfold core
  simp only [h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.1, Bool.false_eq_true, ite_false, reduceCtorEq,
    beq_iff_eq, Bool.and_false, Bool.false_and, decide_false,
    show (Role.free == Role.stl) = false from rfl]
  rw [ite_eq_right (h4 _ h3).1, (h4 _ h3).2]

theorem core_stl {deg : ℕ} {rv : ℕ → ℕ} (h : LS l N T a) (hco : ∀ b ∈ co, Good N T b)
    (h1 : G0 N ≤ T) (h2 : T + 1 < L0 N) :
    core deg rv a co = ({ (settler a co (T % 8)).1 with T := T + 1 }, (settler a co (T % 8)).2) := by
  have h3 := settler_ok (r := T % 8) h hco
  have h4 : ∀ x : Reg, (LS l N T x ∨ LF l N T x) → x.role ≠ .neu ∧ tick x = { x with T := T + 1 } := by
    rintro x (h | h)
    · refine ⟨by rw [h.2.2.2.2.2.1]; decide, ?_⟩
      rw [tick_eq] <;> rw [h.2.1, h.2.2.1] <;> assumption
    · refine ⟨by rw [h.2.2.2.2.2.1]; decide, ?_⟩
      rw [tick_eq] <;> rw [h.2.1, h.2.2.1] <;> assumption
  have h5 := G0_pos N
  have h6 : ¬ T = 0 := by omega
  unfold core
  simp only [h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.1, h.2.2.2.2.1, h6, Bool.false_eq_true, ite_false,
    reduceCtorEq, beq_iff_eq, Bool.false_and, decide_false, beq_eq_false_iff_ne.2 h6]
  rw [ite_eq_right (h4 _ h3).1, (h4 _ h3).2]

/-- A neutral robot stays as it is, or a leader takes its node. -/
theorem core_neu {deg : ℕ} {rv : ℕ → ℕ} (h : a = neuReg a.id) (hco : ∀ b ∈ co, Good N T b)
    (h1 : G0 N ≤ T) (h2 : T + 1 < L0 N) :
    core deg rv a co = (a, none) ∨ ∃ b ∈ co, b.role = .lead ∧ b.cmd = .take ∧
      core deg rv a co = (stlReg a.id b.lab N (T + 1) { par := b.a1, sib := b.a2 }, none) := by
  have e : core deg rv a co = (neutralStep a co, none) := by rw [h]; rfl
  rw [e]
  unfold neutralStep
  split
  · exact Or.inl rfl
  · rename_i b hb
    right
    have h3 := List.find?_some hb
    have h4 := List.mem_of_find?_eq_some hb
    simp only [Bool.and_eq_true, beq_iff_eq] at h3
    refine ⟨b, h4, h3.1, h3.2, ?_⟩
    have h5 : b.N = N ∧ b.T = T := by
      rcases hco b h4 with h | h | h | h | ⟨-, -, -, h⟩
      · rw [h] at h3; simp [neuReg] at h3
      · exact ⟨h.2.1, h.2.2.1⟩
      · exact ⟨h.2.1, h.2.2.1⟩
      · exact ⟨h.2.1, h.2.2.1⟩
      · exact ⟨h.2.1, h.2.2.1⟩
    rw [tick_eq] <;> simp [becomeSet, stlReg, h5, h1, h2]

theorem Good.next_LG {x : Reg} {i : ℕ} (h : LG l N T x) :
    Good N (T + 1) { x with T := T + 1, id := i } ∧ x.lab = l := by
  rcases h with h | h
  · refine ⟨Or.inr (Or.inr (Or.inr (Or.inl ?_))), h.1⟩; simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]
  · refine ⟨Or.inr (Or.inl ?_), h.1⟩; simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]
end

/-! ## One round between snapshots -/

section
variable {S S' : Snap n D k} {N T : ℕ}

theorem CoOf.good {i : Fin k} {co : List Reg} (h : CoOf S i co) (hg : ∀ i, Good N T (S.reg i)) :
    ∀ b ∈ co, Good N T b := by
  intro b hb
  obtain ⟨j, -, -, rfl⟩ := h.mem.1 hb
  exact hg j

theorem Good.stl {a : Reg} (h : Good N T a) (hr : a.role = .stl) : LS a.lab N T a := by
  rcases h with h | h | h | h | ⟨-, -, -, h⟩
  · rw [h] at hr; cases hr
  · exact h
  · have := h.2.2.2.2.2.1; rw [hr] at this; cases this
  · have := h.2.2.2.2.2.1; rw [hr] at this; cases this
  · have := h.2.2.2.2.2.1; rw [hr] at this; cases this

theorem Good.free {a : Reg} (h : Good N T a) (hr : a.role = .free) : LF a.lab N T a := by
  rcases h with h | h | h | h | ⟨-, -, -, h⟩
  · rw [h] at hr; cases hr
  · have := h.2.2.2.2.2.1; rw [hr] at this; cases this
  · exact h
  · have := h.2.2.2.2.2.1; rw [hr] at this; cases this
  · have := h.2.2.2.2.2.1; rw [hr] at this; cases this

theorem Good.lead {a : Reg} (h : Good N T a) (hr : a.role = .lead) : LL0 a.lab N T a := by
  rcases h with h | h | h | h
  · rw [h] at hr; cases hr
  · have := h.2.2.2.2.2.1; rw [hr] at this; cases this
  · have := h.2.2.2.2.2.1; rw [hr] at this; cases this
  · exact h

theorem Good.neu {a : Reg} (h : Good N T a) (hr : a.role = .neu) : a = neuReg a.id := by
  rcases h with h | h | h | h | ⟨-, -, -, h⟩
  · exact h
  all_goals have := h.2.2.2.2.2.1; rw [hr] at this; cases this

/-- **One round of phase G, all modes**: the register invariant goes on; a robot with a label keeps it;
nobody becomes a leader; a neutral robot changes only if a leader takes its node. -/
theorem round_good (hR : Round S S') (hg : ∀ i, Good N T (S.reg i)) (h1 : G0 N ≤ T)
    (h2 : T + 1 < L0 N) (i : Fin k) :
    Good N (T + 1) (S'.reg i) ∧ (S'.reg i).id = (S.reg i).id ∧
      (S'.role i = .lead → S.role i = .lead) ∧
      (S.role i ≠ .neu → S'.role i ≠ .neu ∧ (S'.reg i).lab = (S.reg i).lab) ∧
      (S.role i = .neu → (S'.reg i = S.reg i ∧ S'.pos i = S.pos i) ∨
        ∃ m, S.role m = .lead ∧ (S.reg m).cmd = .take ∧ S.pos m = S.pos i ∧ S'.pos i = S.pos i ∧
          S'.reg i = stlReg (S.reg i).id (S.reg m).lab N (T + 1)
            { par := (S.reg m).a1, sib := (S.reg m).a2 }) := by
  obtain ⟨co, hco, hreg, hpos⟩ := hR.step i
  have hc := hco.good hg
  unfold Snap.role
  unfold outOf at hreg hpos
  generalize S.G.degree (S.pos i) = deg at hreg hpos
  generalize revN (S.G.rev (S.pos i)) = rv at hreg hpos
  have hgi := hg i
  cases hr : (S.reg i).role with
  | neu =>
    have h3 := hgi.neu hr
    rcases core_neu (deg := deg) (rv := rv) h3 hc h1 h2 with h4 | ⟨b, hb, h5, h6, h4⟩
    · rw [h4] at hreg hpos
      have h7 : S'.reg i = S.reg i := hreg
      rw [h7]
      exact ⟨Or.inl h3, rfl, fun h => absurd (hr.symm.trans h) (by decide), fun h => absurd rfl h,
        fun _ => Or.inl ⟨rfl, hpos⟩⟩
    · rw [h4] at hreg hpos
      obtain ⟨m, -, h8, rfl⟩ := hco.mem.1 hb
      have h7 : S'.reg i = stlReg (S.reg i).id (S.reg m).lab N (T + 1)
            { par := (S.reg m).a1, sib := (S.reg m).a2 } := hreg
      rw [h7]
      exact ⟨Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩), rfl,
        fun h => absurd h (by simp [stlReg]), fun h => absurd rfl h,
        fun _ => Or.inr ⟨m, h5, h6, h8, hpos, rfl⟩⟩
  | stl =>
    rw [core_stl (hgi.stl hr) hc h1 h2] at hreg
    have h3 := settler_ok (r := T % 8) (hgi.stl hr) hc
    rw [hreg]
    generalize (settler (S.reg i) co (T % 8)).1 = x at h3
    rcases h3 with h3 | h3
    · exact ⟨Or.inr (Or.inl (by simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode])), rfl, fun h => absurd h (by simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]),
        fun _ => ⟨by simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode], h3.1⟩, fun h => absurd h (by decide)⟩
    · exact ⟨Or.inr (Or.inr (Or.inl (by simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]))), rfl, fun h => absurd h (by simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]),
        fun _ => ⟨by simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode], h3.1⟩, fun h => absurd h (by decide)⟩
  | free =>
    rw [core_free (hgi.free hr) hc h1 h2] at hreg
    have h3 := freeStep_ok (deg := deg) (rv := rv) (r := T % 8) (hgi.free hr) hc
    rw [hreg]
    generalize (freeStep deg rv (S.reg i) co (T % 8)).1 = x at h3
    rcases h3 with h3 | h3
    · exact ⟨Or.inr (Or.inl (by simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode])), rfl, fun h => absurd h (by simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]),
        fun _ => ⟨by simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode], h3.1⟩, fun h => absurd h (by decide)⟩
    · exact ⟨Or.inr (Or.inr (Or.inl (by simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]))), rfl, fun h => absurd h (by simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode]),
        fun _ => ⟨by simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode], h3.1⟩, fun h => absurd h (by decide)⟩
  | lead =>
    rw [core_lead (hgi.lead hr) h1 h2] at hreg
    have h3 := leader_lg (deg := deg) (rv := rv) (co := co) (hgi.lead hr) (by omega) rfl
    rw [hreg]
    generalize (leader deg rv (S.reg i) co (T % 8)).1 = x at h3
    have h4 := Good.next_LG (i := (S.reg i).id) h3
    exact ⟨h4.1, rfl, fun _ => rfl, fun _ => ⟨by rcases h3 with h3 | h3 <;> simp_all [LL, LG, LS, LF, issue, startTour, goUp, goDown, becomeSet, stlReg, gCmd, gMode], h4.2⟩,
      fun h => absurd h (by decide)⟩
end


/-! ## A slot of a robot that covers two nodes -/

/-- The field `here` of a coverer before round `r` of a slot. -/
def hereAt : ℕ → ℕ
  | 2 | 3 | 6 | 7 => 0
  | 4 | 5 => 2
  | _ => 1

/-- The port by which a coverer leaves in round `r` of a slot. -/
def tripPort (B : Reg) (r : ℕ) : Option ℕ :=
  if 1 ≤ r ∧ r ≤ 3 then (if r - 1 < B.plen then some (outAt B (r - 1)) else none)
  else if 5 ≤ r ∧ r ≤ 7 then (if r - 5 < B.plen then some (backAt B (r - 5)) else none)
  else none

/-- The node of a coverer before round `r` of a slot that it begins at `v`. -/
def tripPos (S : Snap n D k) (B : Reg) (v : Fin n) : ℕ → Fin n
  | 0 => v
  | r + 1 => goTo S (tripPos S B v r) (tripPort B r)

/-- The register of a settled robot before round `r` of a slot; `B` is the one at its first home. -/
def midReg (B : Reg) (T r : ℕ) : Reg :=
  { B with T := T, here := if B.two then hereAt r else B.here }

/-- The node of a settled robot before round `r` of a slot. -/
def midPos (S : Snap n D k) (B : Reg) (v : Fin n) (r : ℕ) : Fin n :=
  if B.two then tripPos S B v r else v

theorem goTo_none (S : Snap n D k) (v : Fin n) : goTo S v none = v := rfl

theorem goTo_congr {S S' : Snap n D k} (h : S'.G = S.G) (v : Fin n) (o : Option ℕ) :
    goTo S' v o = goTo S v o := by
  unfold goTo; rw [h]

theorem hop_congr {S S' : Snap n D k} (h : S'.G = S.G) (v : Fin n) (p : ℕ) :
    S'.hop v p = S.hop v p := by
  unfold Snap.hop; rw [h]

theorem pathEnd_congr {S S' : Snap n D k} (h : S'.G = S.G) (l : List ℕ) :
    ∀ v, pathEnd S' v l = pathEnd S v l := by
  induction l with
  | nil => intro v; rfl
  | cons p l ih =>
    intro v
    simp only [pathEnd, hop_congr h]
    congr 1
    funext u
    exact ih u

theorem pathEnd_cons {S : Snap n D k} {v u : Fin n} {p : ℕ} {l : List ℕ}
    (h : pathEnd S v (p :: l) = some u) : pathEnd S (goTo S v (some p)) l = some u := by
  simp only [pathEnd] at h
  cases h1 : S.hop v p with
  | none => rw [h1] at h; cases h
  | some x => rw [h1] at h; rw [goTo_hop h1]; exact h

theorem tripPos_out {S : Snap n D k} {B : Reg} {v u : Fin n} (hp : B.plen ≤ 3)
    (h : pathEnd S v (outs B) = some u) : tripPos S B v 4 = u ∧ tripPos S B v 5 = u := by
  have h5 : tripPos S B v 5 = tripPos S B v 4 := rfl
  rw [h5]
  refine ⟨?_, ?_⟩ <;>
  · unfold outs at h
    obtain h0 | h0 | h0 | h0 : B.plen = 0 ∨ B.plen = 1 ∨ B.plen = 2 ∨ B.plen = 3 := by omega
    all_goals
      rw [h0] at h
      simp only [tripPos, tripPort, h0, outAt]
      simp only [List.take_zero, List.take_succ_cons] at h
      norm_num [goTo_none]
      first
        | exact Option.some.inj h
        | exact Option.some.inj (pathEnd_cons h)
        | exact Option.some.inj (pathEnd_cons (pathEnd_cons h))
        | exact Option.some.inj (pathEnd_cons (pathEnd_cons (pathEnd_cons h)))

theorem tripPos_back {S : Snap n D k} {B : Reg} {v u : Fin n} (hp : B.plen ≤ 3)
    (h1 : tripPos S B v 5 = u) (h : pathEnd S u (backs B) = some v) : tripPos S B v 8 = v := by
  have h5 : tripPos S B v 8 = goTo S (goTo S (goTo S u (tripPort B 5)) (tripPort B 6))
    (tripPort B 7) := by rw [← h1]; rfl
  rw [h5]
  unfold backs at h
  obtain h0 | h0 | h0 | h0 : B.plen = 0 ∨ B.plen = 1 ∨ B.plen = 2 ∨ B.plen = 3 := by omega
  all_goals
    rw [h0] at h
    simp only [tripPort, h0, backAt]
    simp only [List.take_zero, List.take_succ_cons] at h
    norm_num [goTo_none]
    first
      | exact Option.some.inj h
      | exact Option.some.inj (pathEnd_cons h)
      | exact Option.some.inj (pathEnd_cons (pathEnd_cons h))
      | exact Option.some.inj (pathEnd_cons (pathEnd_cons (pathEnd_cons h)))

/-- A settled robot at its first home, without a command. -/
structure BaseS (N : ℕ) (B : Reg) : Prop where
  stl : B.role = .stl
  walk : B.walk = false
  here : B.here = 1
  cmd : B.cmd = .no
  trip : B.trip = if B.two then B.trip else 0
  trip2 : B.two = true → B.trip = 2 ∨ B.trip = 3
  size : B.N = N

/-- What the robots with a settled robot of the tree `l` must not do in round `r`. -/
def QuietS (l r : ℕ) (two : Bool) (co : List Reg) : Prop :=
  ∀ b ∈ co, b.walk = false ∧ (b.lab = l → (b.role = .lead ∨ b.role = .stl) →
    (b.cmd = .no ∨ b.cmd = .take ∨ (b.cmd = .unpair ∧ (two = true → 6 ≤ r)))) ∧
    (b.lab = l → b.role = .stl → b.trip ≠ 1)

theorem settlerRest_quiet {a : Reg} {co : List Reg} {r T N : ℕ} (hN : a.N = N) (hT : a.T = T)
    (h : T < L0 N) (hq : ∀ b ∈ co, b.lab = a.lab → b.role = .stl → b.trip ≠ 1) :
    settlerRest a co r = (a, none) := by
  unfold settlerRest
  have h1 : (decide (L0 a.N ≤ a.T) && r == 0) = false := by
    rw [hN, hT]; simp; omega
  dsimp only
  rw [h1]
  simp only [Bool.false_eq_true, ite_false]
  have h2 : (if (r == 4) = true then co.find? fun b => b.role == .stl && b.trip == 1 && b.lab == a.lab &&
      b.here == 2 else none) = none := by
    split
    · rw [List.find?_eq_none]
      intro b hb h3
      simp only [Bool.and_eq_true, beq_iff_eq] at h3
      exact hq b hb h3.1.2 h3.1.1.1 h3.1.1.2
    · rfl
  rw [h2]

/-- A settled robot with one home does nothing. -/
theorem settler_one {a : Reg} {co : List Reg} {r T N : ℕ} (hN : a.N = N) (hT : a.T = T)
    (h : T < L0 N) (h2 : a.two = false) (h3 : a.trip = 0) (hs : a.role = .stl)
    (hq : QuietS a.lab r false co) :
    settler a co r = (if a.cmd != .no && decide (5 ≤ r) then { a with cmd := .no } else a, none) := by
  have h4 : settlerOne a co r = (a, none) := by
    unfold settlerOne
    have h5 : (co.find? fun b => (b.walk || b.role == .lead || b.role == .stl) && b.cmd != .no &&
        b.cmd != .take && b.cmd != .unpair && (b.walk || b.lab == a.lab)) = none := by
      rw [List.find?_eq_none]
      intro b hb h6
      obtain ⟨h7, h8, -⟩ := hq b hb
      simp only [h7, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Bool.false_eq_true,
        false_or] at h6
      rcases h8 h6.2 h6.1.1.1.1 with h9 | h9 | h9
      · exact h6.1.1.1.2 h9
      · exact h6.1.1.2 h9
      · exact h6.1.2 h9.1
    rw [h5]
    exact settlerRest_quiet hN hT h fun b hb => (hq b hb).2.2
  unfold settler
  simp only [h2, h3, Bool.false_or, bne_self_eq_false, Bool.false_eq_true, ite_false, h4, hs,
    beq_self_eq_true, Bool.true_and]
  split <;> rfl

/-- The register of a coverer that has given up its second home. -/
def single (B : Reg) : Reg :=
  { B with here := 1, trip := 0, two := false, rec1 := {}, plen := 0 }

/-- A coverer makes its trip. -/
theorem settler_two {B : Reg} {co : List Reg} {r T N : ℕ} (hB : BaseS N B) (h2 : B.two = true)
    (hr : r < 8) (hq : QuietS B.lab r true co) :
    settler (midReg B T r) co r =
      (if r = 7 ∧ B.trip = 3 then { single B with T := T } else midReg B T (r + 1),
        tripPort B r) := by
  have hc : (midReg B T r).cmd = .no := hB.cmd
  have h5 : (midReg B T r).here = hereAt r := by simp [midReg, h2]
  have h4 : (midReg B T r).here = 0 ∨ (co.find? fun b => (b.role == .lead || b.role == .stl) &&
          b.lab == (midReg B T r).lab && b.cmd != .no && b.cmd != .take && b.cmd != .pair) = none := by
    by_cases h6 : (midReg B T r).here = 0
    · exact Or.inl h6
    · right
      rw [h5] at h6
      rw [List.find?_eq_none]
      intro b hb h8
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h8
      rcases (hq b hb).2.1 h8.1.1.1.2 h8.1.1.1.1 with h9 | h9 | h9
      · exact h8.1.1.2 h9
      · exact h8.1.2 h9
      · have h10 := h9.2 rfl
        obtain rfl | rfl : r = 6 ∨ r = 7 := by omega
        · exact h6 rfl
        · exact h6 rfl
  have ht : (midReg B T r).trip = B.trip := rfl
  have h1 : ¬ B.trip = 1 := by rcases hB.trip2 h2 with h | h <;> omega
  have hs : (midReg B T r).two = true := h2
  unfold settler
  simp only [hs, Bool.true_or, ite_true, hc, bne_self_eq_false, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ite_false]
  unfold settlerTwo
  rcases h4 with h4 | h4 <;> rw [h4] <;>
    simp only [beq_self_eq_true, ite_true, ite_self, ht, h1, beq_iff_eq, Bool.and_false,
      Bool.false_and, Bool.and_eq_true, false_and, and_false, ite_false] <;>
    interval_cases r <;>
    simp [tripPort, midReg, hereAt, h2, outAt, backAt, single]

/-- The settled robot at a second home hears `unpair` in round 5: it will give up this home. -/
theorem settler_unpair {B : Reg} {co : List Reg} {T N : ℕ} (hB : BaseS N B) (h2 : B.two = true)
    (hq : ∀ b ∈ co, (b.role = .lead ∨ b.role = .stl) → b.lab = B.lab → b.cmd ≠ .no → b.cmd ≠ .take →
      b.cmd ≠ .pair → b.cmd = .unpair)
    (hu : ∃ b ∈ co, (b.role = .lead ∨ b.role = .stl) ∧ b.lab = B.lab ∧ b.cmd = .unpair) :
    settler (midReg B T 5) co 5 = (midReg { B with trip := 3 } T 6, tripPort B 5) := by
  have hc : (midReg B T 5).cmd = .no := hB.cmd
  have h5 : (midReg B T 5).here = 2 := by simp [midReg, h2, hereAt]
  have hs : (midReg B T 5).two = true := h2
  have hl : (midReg B T 5).lab = B.lab := rfl
  have h7 : ∃ b, (co.find? fun b => (b.role == .lead || b.role == .stl) &&
      b.lab == (midReg B T 5).lab && b.cmd != .no && b.cmd != .take && b.cmd != .pair) = some b ∧
      b.cmd = .unpair := by
    cases h8 : (co.find? fun b => (b.role == .lead || b.role == .stl) &&
      b.lab == (midReg B T 5).lab && b.cmd != .no && b.cmd != .take && b.cmd != .pair) with
    | none =>
      exfalso
      rw [List.find?_eq_none] at h8
      obtain ⟨b, hb, h9, h10, h11⟩ := hu
      exact h8 b hb (by simp [h9, h10, h11, hl])
    | some b =>
      have h9 := List.find?_some h8
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h9
      exact ⟨b, rfl, hq b (List.mem_of_find?_eq_some h8) h9.1.1.1.1 h9.1.1.1.2 h9.1.1.2 h9.1.2 h9.2⟩
  obtain ⟨b, h7, h8⟩ := h7
  unfold settler
  simp only [hs, Bool.true_or, ite_true, hc, bne_self_eq_false, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ite_false]
  unfold settlerTwo
  rw [h7]
  simp [h5, h8, tripPort, midReg, hereAt, h2, backAt]

/-- An unsettled robot that waits: nobody commands it. -/
theorem free_quiet {deg : ℕ} {rv : ℕ → ℕ} {o : Reg} {co : List Reg} {r : ℕ} (h1 : o.transit = false)
    (h2 : o.probe ≠ 2) (h3 : o.claim = 0) (hr : r < 7) (hw : ∀ b ∈ co, b.walk = false)
    (hq : ∀ b ∈ co, b.role = .lead → b.lab = o.lab → b.cmd = .unpair →
      ∀ c ∈ co, c.role = .stl → c.lab = o.lab → c.here ≠ 2) :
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
    unfold follow
    have h7 : (b.cmd == .take && o.claim != 0) = false := by simp [h3]
    have h8 : (if (b.cmd == .unpair && minFree o co) = true then
        co.find? fun c => c.role == .stl && c.lab == o.lab && c.here == 2 else none) = none := by
      split
      · rename_i h9
        simp only [Bool.and_eq_true, beq_iff_eq] at h9
        rw [List.find?_eq_none]
        intro c hc h10
        simp only [Bool.and_eq_true, beq_iff_eq] at h10
        exact hq b h5 h6.1 h6.2 h9.1 c hc h10.1.1 h10.1.2 h10.2
      · rfl
    simp only [h7, Bool.false_and, Bool.false_eq_true, ite_false, h8]
    rw [ite_eq_right (by simp; omega)]

/-- An unsettled robot that waits: a command `unpair` is for a smaller one. -/
theorem free_quiet' {deg : ℕ} {rv : ℕ → ℕ} {o : Reg} {co : List Reg} {r : ℕ} (h1 : o.transit = false)
    (h2 : o.probe ≠ 2) (h3 : o.claim = 0) (hr : r < 7) (hw : ∀ b ∈ co, b.walk = false)
    (hq : minFree o co = false) :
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
    unfold follow
    have h7 : (b.cmd == .take && o.claim != 0) = false := by simp [h3]
    have h8 : (if (b.cmd == .unpair && minFree o co) = true then
        co.find? fun c => c.role == .stl && c.lab == o.lab && c.here == 2 else none) = none := by
      rw [hq]; simp
    simp only [h7, Bool.false_and, Bool.false_eq_true, ite_false, h8]
    rw [ite_eq_right (by simp; omega)]

/-- An unsettled robot whose tree has no leader does nothing. -/
theorem free_alone {deg : ℕ} {rv : ℕ → ℕ} {o : Reg} {co : List Reg} {r : ℕ} (h1 : o.transit = false)
    (h2 : o.probe ≠ 2) (hw : ∀ b ∈ co, b.walk = false)
    (hq : ∀ b ∈ co, b.role = .lead → b.lab ≠ o.lab) : freeStep deg rv o co r = (o, none) := by
  unfold freeStep
  rw [ite_eq_right (by simp [h1]), ite_eq_right (by simp [h2])]
  have h4 : (if (r == 1) = true then co.find? fun b => b.walk && b.mode == .t2end && b.fini
      else none) = none := by
    split
    · rw [List.find?_eq_none]
      intro b hb h5
      simp [hw b hb] at h5
    · rfl
  have h5 : (co.find? fun b => (b.role == .lead && b.lab == o.lab) || (b.walk && b.carry)) = none := by
    rw [List.find?_eq_none]
    intro b hb h6
    simp only [hw b hb, Bool.false_and, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at h6
    exact hq b hb h6.1 h6.2
  rw [h4]
  dsimp only
  rw [h5]

/-- In round 7 an unsettled robot follows its leader. -/
theorem free_follow {deg : ℕ} {rv : ℕ → ℕ} {o : Reg} {co : List Reg} {q : Option ℕ}
    (h1 : o.transit = false) (h2 : o.probe ≠ 2) (h3 : o.claim = 0) (hw : ∀ b ∈ co, b.walk = false)
    (hq : ∀ b ∈ co, b.role = .lead → b.lab = o.lab → b.cmd = .unpair →
      ∀ c ∈ co, c.role = .stl → c.lab = o.lab → c.here ≠ 2)
    (hl : ∀ b ∈ co, b.role = .lead → b.lab = o.lab →
      b.probe = 0 ∧ b.claim = 0 ∧ b.carry = true ∧ b.mv = q)
    (he : ∃ b ∈ co, b.role = .lead ∧ b.lab = o.lab) :
    freeStep deg rv o co 7 = (o, q) := by
  unfold freeStep
  rw [ite_eq_right (by simp [h1]), ite_eq_right (by simp [h2])]
  simp only [show ((7 : ℕ) == 1) = false from rfl, Bool.false_eq_true, ite_false]
  split
  · rename_i hb
    exfalso
    rw [List.find?_eq_none] at hb
    obtain ⟨b, h4, h5, h6⟩ := he
    exact hb b h4 (by simp [h5, h6])
  · rename_i b hb
    have h5 := List.mem_of_find?_eq_some hb
    have h6 := List.find?_some hb
    simp only [hw b h5, Bool.false_and, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at h6
    rw [ite_eq_right (by simp [hw b h5])]
    unfold follow
    have h7 : (b.cmd == .take && o.claim != 0) = false := by simp [h3]
    have h8 : (if (b.cmd == .unpair && minFree o co) = true then
        co.find? fun c => c.role == .stl && c.lab == o.lab && c.here == 2 else none) = none := by
      split
      · rename_i h9
        simp only [Bool.and_eq_true, beq_iff_eq] at h9
        rw [List.find?_eq_none]
        intro c hc h10
        simp only [Bool.and_eq_true, beq_iff_eq] at h10
        exact hq b h5 h6.1 h6.2 h9.1 c hc h10.1.1 h10.1.2 h10.2
      · rfl
    obtain ⟨h9, h10, h11, h12⟩ := hl b h5 h6.1 h6.2
    simp only [h7, Bool.false_and, Bool.false_eq_true, ite_false, h8]
    simp [h9, h10, h11, h12]

/-- The least unsettled robot settles at the second home `c` of the coverer that leaves. -/
theorem free_settle {deg : ℕ} {rv : ℕ → ℕ} {o x : Reg} {co : List Reg} {r : ℕ}
    (h1 : o.transit = false) (h2 : o.probe ≠ 2) (h3 : o.claim = 0) (hw : ∀ b ∈ co, b.walk = false)
    (hl : ∀ b ∈ co, b.role = .lead → b.lab = o.lab → b.cmd = .unpair)
    (he : ∃ b ∈ co, b.role = .lead ∧ b.lab = o.lab) (hm : minFree o co = true)
    (hc : ∀ c ∈ co, c.role = .stl → c.lab = o.lab → c.here = 2 → c.rec1 = x.rec1)
    (hx : ∃ c ∈ co, c.role = .stl ∧ c.lab = o.lab ∧ c.here = 2) :
    freeStep deg rv o co r = (stlReg o.id o.lab o.N o.T x.rec1, none) := by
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
  · rename_i hb
    exfalso
    rw [List.find?_eq_none] at hb
    obtain ⟨b, h4, h5, h6⟩ := he
    exact hb b h4 (by simp [h5, h6])
  · rename_i b hb
    have h5 := List.mem_of_find?_eq_some hb
    have h6 := List.find?_some hb
    simp only [hw b h5, Bool.false_and, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at h6
    rw [ite_eq_right (by simp [hw b h5])]
    unfold follow
    have h7 : (b.cmd == .take && o.claim != 0) = false := by simp [h3]
    obtain ⟨c, h8, h9⟩ : ∃ c, (co.find? fun c => c.role == .stl && c.lab == o.lab && c.here == 2) =
        some c ∧ c.rec1 = x.rec1 := by
      cases h8 : (co.find? fun c => c.role == .stl && c.lab == o.lab && c.here == 2) with
      | none =>
        exfalso
        rw [List.find?_eq_none] at h8
        obtain ⟨c, h9, h10, h11, h12⟩ := hx
        exact h8 c h9 (by simp [h10, h11, h12])
      | some c =>
        have h9 := List.find?_some h8
        simp only [Bool.and_eq_true, beq_iff_eq] at h9
        exact ⟨c, rfl, hc c (List.mem_of_find?_eq_some h8) h9.1.1 h9.1.2 h9.2⟩
    have h10 : (b.cmd == .unpair) = true := by simp [hl b h5 h6.1 h6.2]
    simp only [h7, Bool.false_and, Bool.false_eq_true, ite_false, h10, hm, Bool.and_self, ite_true,
      h8, becomeSet, h9]


/-! ## A slot of a whole tree -/

/-- The nine snapshots of a slot of phase G that begins at clock `T₀`. -/
structure SlotRun (sn : ℕ → Snap n D k) (N T₀ : ℕ) : Prop where
  round : ∀ r < 8, Round (sn r) (sn (r + 1))
  good : ∀ i, Good N T₀ ((sn 0).reg i)
  div : T₀ % 8 = 0
  lo : G0 N ≤ T₀
  hi : T₀ + 8 < L0 N

theorem SlotRun.graph {sn : ℕ → Snap n D k} {N T₀ : ℕ} (h : SlotRun sn N T₀) :
    ∀ r ≤ 8, (sn r).G = (sn 0).G := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih => intro hr; rw [(h.round r (by omega)).graph, ih (by omega)]

theorem SlotRun.goods {sn : ℕ → Snap n D k} {N T₀ : ℕ} (h : SlotRun sn N T₀) :
    ∀ r ≤ 8, ∀ i, Good N (T₀ + r) ((sn r).reg i) := by
  intro r
  induction r with
  | zero => intro _; exact h.good
  | succ r ih =>
    intro hr i
    have h1 := h.lo
    have h2 := h.hi
    exact (round_good (h.round r (by omega)) (ih (by omega)) (by omega) (by omega) i).1

/-- The robots with the label `l` outside `X`, before round `r` of a slot: `B` are their registers and
`P` their nodes at the beginning. -/
structure Mid (S₀ S : Snap n D k) (l : ℕ) (X : Fin k → Prop) (B : Fin k → Reg) (P : Fin k → Fin n)
    (T r : ℕ) : Prop where
  stl : ∀ i, ¬ X i → (B i).role = .stl → (B i).lab = l →
    S.reg i = midReg (B i) T r ∧ S.pos i = midPos S₀ (B i) (P i) r
  free : ∀ i, ¬ X i → (B i).role = .free → (B i).lab = l →
    S.reg i = { B i with T := T } ∧ S.pos i = P i
  back : ∀ i, ¬ X i → S.role i ≠ .neu → (S.reg i).lab = l →
    (B i).lab = l ∧ ((B i).role = .stl ∨ (B i).role = .free)

/-- What the registers `B` satisfy. -/
structure Cast (N l : ℕ) (X : Fin k → Prop) (B : Fin k → Reg) : Prop where
  stl : ∀ i, ¬ X i → (B i).role = .stl → (B i).lab = l → BaseS N (B i)
  free : ∀ i, ¬ X i → (B i).role = .free → (B i).lab = l →
    (B i).transit = false ∧ (B i).probe ≠ 2 ∧ (B i).claim = 0

section
variable {S₀ S S' : Snap n D k} {l N T r : ℕ} {X : Fin k → Prop} {B : Fin k → Reg}
  {P : Fin k → Fin n}

/-- The robots outside `X` with the label `l` give no command. -/
theorem Mid.quiet (hM : Mid S₀ S l X B P T r) (hC : Cast N l X B) (i : Fin k) (hX : ¬ X i)
    (h1 : S.role i ≠ .neu) (h2 : (S.reg i).lab = l) :
    (S.reg i).cmd = .no ∨ (S.role i = .free) := by
  obtain ⟨h3, h4 | h4⟩ := hM.back i hX h1 h2
  · left; rw [(hM.stl i hX h4 h3).1]; exact (hC.stl i hX h4 h3).cmd
  · right; unfold Snap.role; rw [(hM.free i hX h4 h3).1]; exact h4

theorem Mid.of_stl (hM : Mid S₀ S l X B P T r) (i : Fin k) (hX : ¬ X i)
    (h1 : S.role i = .stl) (h2 : (S.reg i).lab = l) : (B i).role = .stl ∧ (B i).lab = l := by
  obtain ⟨h3, h4 | h4⟩ := hM.back i hX (by rw [h1]; decide) h2
  · exact ⟨h4, h3⟩
  · unfold Snap.role at h1; rw [(hM.free i hX h4 h3).1] at h1
    exact absurd (h4.symm.trans h1) (by decide)

theorem Mid.of_free (hM : Mid S₀ S l X B P T r) (i : Fin k) (hX : ¬ X i)
    (h1 : S.role i = .free) (h2 : (S.reg i).lab = l) : (B i).role = .free ∧ (B i).lab = l := by
  obtain ⟨h3, h4 | h4⟩ := hM.back i hX (by rw [h1]; decide) h2
  · unfold Snap.role at h1; rw [(hM.stl i hX h4 h3).1] at h1
    exact absurd (h4.symm.trans h1) (by decide)
  · exact ⟨h4, h3⟩

theorem Mid.not_lead (hM : Mid S₀ S l X B P T r) (i : Fin k) (hX : ¬ X i)
    (h1 : S.role i = .lead) (h2 : (S.reg i).lab = l) : False := by
  obtain ⟨h3, h4 | h4⟩ := hM.back i hX (by rw [h1]; decide) h2
  · unfold Snap.role at h1; rw [(hM.stl i hX h4 h3).1] at h1
    exact absurd (h4.symm.trans h1) (by decide)
  · unfold Snap.role at h1; rw [(hM.free i hX h4 h3).1] at h1
    exact absurd (h4.symm.trans h1) (by decide)

theorem BaseS.trip_ne {b : Reg} (h : BaseS N b) : b.trip ≠ 1 := by
  cases h2 : b.two
  · have := h.trip; rw [h2] at this; simp at this; omega
  · rcases h.trip2 h2 with h | h <;> omega

/-- The robots of `X` do not disturb the others in round `r`. -/
def Still (S : Snap n D k) (l : ℕ) (X : Fin k → Prop) (r : ℕ) : Prop :=
  ∀ i, X i → S.role i ≠ .neu → (S.reg i).lab = l →
    ((S.reg i).cmd = .no ∨ ((S.reg i).cmd = .unpair ∧ 6 ≤ r)) ∧
    (S.role i = .stl → (S.reg i).trip ≠ 1 ∧ (S.reg i).here ≠ 2)

/-- The register of a settled robot after its slot. -/
def endReg (B : Reg) : Reg := if B.role = .stl ∧ B.two = true ∧ B.trip = 3 then single B else B

theorem midReg_end {b : Reg} (h : b.here = 1) (T T' : ℕ) :
    { midReg b T 8 with T := T' } = { b with T := T' } := by
  cases b
  simp only at h
  subst h
  simp [midReg, hereAt]

/-- One round for the settled robots outside `X`. -/
theorem mid_stl (hR : Round S S') (hG : S.G = S₀.G) (hg : ∀ i, Good N T (S.reg i)) (h1 : G0 N ≤ T)
    (h2 : T + 1 < L0 N) (hr : T % 8 = r) (hM : Mid S₀ S l X B P T r) (hC : Cast N l X B)
    (hS : Still S l X r) (i : Fin k) (hX : ¬ X i) (h3 : (B i).role = .stl) (h4 : (B i).lab = l) :
    S'.reg i = (if r = 7 then { endReg (B i) with T := T + 1 } else midReg (B i) (T + 1) (r + 1)) ∧
      S'.pos i = midPos S₀ (B i) (P i) (r + 1) := by
  obtain ⟨co, hco, hreg, hpos⟩ := hR.step i
  have hc := hco.good hg
  obtain ⟨h5, h6⟩ := hM.stl i hX h3 h4
  have hb := hC.stl i hX h3 h4
  have hq : QuietS (B i).lab r (B i).two co := by
    intro b hb'
    obtain ⟨j, -, -, rfl⟩ := hco.mem.1 hb'
    refine ⟨(good_cmd (hg j)).2, fun h7 h8 => ?_, fun h7 h8 => ?_⟩
    · rw [h4] at h7
      have h9 : S.role j ≠ .neu := by unfold Snap.role; rcases h8 with h8 | h8 <;> rw [h8] <;> decide
      by_cases hj : X j
      · rcases (hS j hj h9 h7).1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨h.1, fun _ => h.2⟩)
      · rcases hM.quiet hC j hj h9 h7 with h | h
        · exact Or.inl h
        · unfold Snap.role at h; rcases h8 with h8 | h8 <;> rw [h8] at h <;> cases h
    · rw [h4] at h7
      by_cases hj : X j
      · exact ((hS j hj (by unfold Snap.role; rw [h8]; decide) h7).2 h8).1
      · obtain ⟨h9, h10⟩ := hM.of_stl j hj h8 h7
        rw [(hM.stl j hj h9 h10).1]
        exact (hC.stl j hj h9 h10).trip_ne
  have hstl : (S.reg i).role = .stl := by rw [h5]; exact h3
  unfold outOf at hreg hpos
  rw [core_stl ((hg i).stl hstl) hc h1 h2, hr, h5] at hreg hpos
  have hr8 : r < 8 := by omega
  cases htw : (B i).two with
  | true =>
    rw [htw] at hq
    rw [settler_two hb htw hr8 hq] at hreg hpos
    constructor
    · rw [hreg]
      unfold endReg
      by_cases h7 : r = 7
      · by_cases h8 : (B i).trip = 3
        · simp only [h7, h8, htw, h3, and_self, ite_true]; rfl
        · rw [ite_eq_right (fun h => h8 h.2), ite_eq_left h7, ite_eq_right (fun h => h8 h.2.2), h7]
          exact midReg_end hb.here T (T + 1)
      · simp only [h7, false_and, ite_false]; rfl
    · rw [hpos, h6, goTo_congr hG]
      simp only [midPos, htw, ite_true]
      rfl
  | false =>
    rw [htw] at hq
    have h7 : midReg (B i) T r = { B i with T := T } := by simp [midReg, htw]
    rw [h7] at hreg hpos
    rw [settler_one (a := { B i with T := T }) (T := T) (N := N) hb.size rfl (by omega) htw
      (by have := hb.trip; rw [htw] at this; exact this) h3 hq] at hreg hpos
    have h8 : (({ B i with T := T } : Reg).cmd != .no) = false := by simp [hb.cmd]
    rw [h8] at hreg
    constructor
    · rw [hreg]
      unfold endReg midReg
      simp only [htw, Bool.false_eq_true, false_and, and_false, ite_false, Bool.false_and, ite_self]
    · rw [hpos, h6]
      simp only [midPos, htw, Bool.false_eq_true, ite_false]
      rfl

/-- The labels after a round. -/
theorem mid_back (hR : Round S S') (hg : ∀ i, Good N T (S.reg i)) (h1 : G0 N ≤ T)
    (h2 : T + 1 < L0 N) (hM : Mid S₀ S l X B P T r)
    (hS : ∀ i, X i → S.role i = .lead → (S.reg i).lab = l → (S.reg i).cmd ≠ .take) (i : Fin k)
    (hX : ¬ X i) (h3 : S'.role i ≠ .neu) (h4 : (S'.reg i).lab = l) :
    (B i).lab = l ∧ ((B i).role = .stl ∨ (B i).role = .free) := by
  obtain ⟨-, -, -, h5, h6⟩ := round_good hR hg h1 h2 i
  by_cases h7 : S.role i = .neu
  · exfalso
    rcases h6 h7 with ⟨h8, -⟩ | ⟨m, h8, h9, -, -, h10⟩
    · unfold Snap.role at h3 h7; rw [h8] at h3; exact h3 h7
    · rw [h10] at h4
      have h11 : (S.reg m).lab = l := h4
      by_cases hm : X m
      · exact hS m hm h8 h11 h9
      · exact hM.not_lead m hm h8 h11
  · exact hM.back i hX h7 ((h5 h7).2.symm.trans h4)

/-- One of the rounds 0 to 6. -/
theorem mid_step (hR : Round S S') (hG : S.G = S₀.G) (hg : ∀ i, Good N T (S.reg i)) (h1 : G0 N ≤ T)
    (h2 : T + 1 < L0 N) (hr : T % 8 = r) (hr7 : r < 7) (hM : Mid S₀ S l X B P T r)
    (hC : Cast N l X B) (hS : Still S l X r) : Mid S₀ S' l X B P (T + 1) (r + 1) := by
  refine ⟨fun i hX h3 h4 => ?_, fun i hX h3 h4 => ?_, ?_⟩
  · have h := mid_stl hR hG hg h1 h2 hr hM hC hS i hX h3 h4
    rw [ite_eq_right (by omega)] at h
    exact h
  · obtain ⟨co, hco, hreg, hpos⟩ := hR.step i
    have hc := hco.good hg
    obtain ⟨h5, h6⟩ := hM.free i hX h3 h4
    obtain ⟨hb1, hb2, hb3⟩ := hC.free i hX h3 h4
    have hfr : (S.reg i).role = .free := by rw [h5]; exact h3
    unfold outOf at hreg hpos
    rw [core_free ((hg i).free hfr) hc h1 h2, hr, h5] at hreg hpos
    have hrp := And.intro hreg hpos
    clear hreg hpos
    rw [free_quiet (o := { B i with T := T }) hb1 hb2 hb3 hr7 (fun b hb => (good_cmd (hc b hb)).2) ?_] at hrp
    · obtain ⟨hreg, hpos⟩ := hrp
      exact ⟨hreg, hpos.trans h6⟩
    · intro b hb h7 h8 h9 c hc' h10 h11
      obtain ⟨j, -, -, rfl⟩ := hco.mem.1 hb
      obtain ⟨m, -, -, rfl⟩ := hco.mem.1 hc'
      have h8 : (S.reg j).lab = l := h8.trans h4
      have h11 : (S.reg m).lab = l := h11.trans h4
      have hr6 : r = 6 := by
        by_cases hj : X j
        · rcases (hS j hj (by unfold Snap.role; rw [h7]; decide) h8).1 with h | h
          · rw [h] at h9; cases h9
          · omega
        · exact (hM.not_lead j hj h7 h8).elim
      by_cases hm : X m
      · exact ((hS m hm (by unfold Snap.role; rw [h10]; decide) h11).2 h10).2
      · obtain ⟨h12, h13⟩ := hM.of_stl m hm h10 h11
        rw [(hM.stl m hm h12 h13).1, hr6]
        unfold midReg hereAt
        dsimp only
        split
        · decide
        · rw [(hC.stl m hm h12 h13).here]; decide
  · refine mid_back hR hg h1 h2 hM fun i hX h3 h4 h5 => ?_
    rcases (hS i hX (by rw [h3]; decide) h4).1 with h | h
    · rw [h] at h5; cases h5
    · rw [h.1] at h5; cases h5

/-- Round 7 for the unsettled robots: they follow the leader. -/
theorem mid_free_end {q : Option ℕ} (hR : Round S S') (hG : S.G = S₀.G)
    (hg : ∀ i, Good N T (S.reg i)) (h1 : G0 N ≤ T)
    (h2 : T + 1 < L0 N) (hr : T % 8 = 7) (hM : Mid S₀ S l X B P T 7)
    (hC : Cast N l X B) (hS : Still S l X 7) (i : Fin k) (hX : ¬ X i) (h3 : (B i).role = .free)
    (h4 : (B i).lab = l) (hL : ∀ j, X j → S.role j = .lead → (S.reg j).lab = l →
      (S.reg j).probe = 0 ∧ (S.reg j).claim = 0 ∧ (S.reg j).carry = true ∧ (S.reg j).mv = q)
    (he : ∃ j, X j ∧ S.role j = .lead ∧ (S.reg j).lab = l ∧ S.pos j = P i) :
    S'.reg i = { B i with T := T + 1 } ∧ S'.pos i = goTo S₀ (P i) q := by
  obtain ⟨co, hco, hreg, hpos⟩ := hR.step i
  have hc := hco.good hg
  obtain ⟨h5, h6⟩ := hM.free i hX h3 h4
  obtain ⟨hb1, hb2, hb3⟩ := hC.free i hX h3 h4
  have hfr : (S.reg i).role = .free := by rw [h5]; exact h3
  unfold outOf at hreg hpos
  rw [core_free ((hg i).free hfr) hc h1 h2, hr, h5] at hreg hpos
  have hrp := And.intro hreg hpos
  clear hreg hpos
  rw [free_follow (o := { B i with T := T }) (q := q) hb1 hb2 hb3 (fun b hb => (good_cmd (hc b hb)).2) ?_ ?_ ?_] at hrp
  · obtain ⟨hreg, hpos⟩ := hrp
    exact ⟨hreg, by rw [hpos, h6, goTo_congr hG]⟩
  · intro b hb h7 h8 h9 c hc' h10 h11
    obtain ⟨m, -, -, rfl⟩ := hco.mem.1 hc'
    have h11 : (S.reg m).lab = l := h11.trans h4
    by_cases hm : X m
    · exact ((hS m hm (by unfold Snap.role; rw [h10]; decide) h11).2 h10).2
    · obtain ⟨h12, h13⟩ := hM.of_stl m hm h10 h11
      rw [(hM.stl m hm h12 h13).1]
      unfold midReg hereAt
      dsimp only
      split
      · decide
      · rw [(hC.stl m hm h12 h13).here]; decide
  · intro b hb h7 h8
    obtain ⟨j, -, -, rfl⟩ := hco.mem.1 hb
    have h8 : (S.reg j).lab = l := h8.trans h4
    by_cases hj : X j
    · exact hL j hj h7 h8
    · exact (hM.not_lead j hj h7 h8).elim
  · obtain ⟨j, hj, h7, h8, h9⟩ := he
    exact ⟨S.reg j, hco.mem.2 ⟨j, fun h => hX (h ▸ hj), h9.trans h6.symm, rfl⟩, h7, h8.trans h4.symm⟩

/-- **Round 5 after the command `unpair`** at the node `b`: the coverer `i₀`, whose second home is `b`,
will give it up, and the least unsettled robot `m`, if there is one, settles there. -/
theorem mid_hit {ld i₀ : Fin k} {m : Option (Fin k)} {b : Fin n} (hR : Round S S') (hG : S.G = S₀.G)
    (hg : ∀ i, Good N T (S.reg i)) (h1 : G0 N ≤ T) (h2 : T + 1 < L0 N) (hr : T % 8 = 5)
    (hM : Mid S₀ S l (· = ld) B P T 5) (hC : Cast N l (· = ld) B)
    (hlab : (S.reg ld).lab = l) (hcmd : (S.reg ld).cmd = .unpair) (hpld : S.pos ld = b)
    (hrole : S.role ld = .lead ∨ (S.role ld = .stl ∧ m = none ∧ (S.reg ld).trip = 0 ∧
      (S.reg ld).here = 1))
    (hi1 : i₀ ≠ ld) (hi2 : (B i₀).role = .stl) (hi3 : (B i₀).lab = l) (hi4 : (B i₀).two = true)
    (hi5 : midPos S₀ (B i₀) (P i₀) 5 = b)
    (huniq : ∀ i, i ≠ ld → (B i).role = .stl → (B i).lab = l → (B i).two = true →
      midPos S₀ (B i) (P i) 5 = b → i = i₀)
    (hfree : ∀ i, i ≠ ld → (B i).role = .free → (B i).lab = l → P i = b ∧ m ≠ none)
    (hid : ∀ i j, (S.reg i).id = (S.reg j).id → i = j)
    (hm : ∀ m₀, m = some m₀ → m₀ ≠ ld ∧ (B m₀).role = .free ∧ (B m₀).lab = l ∧
      ∀ i, i ≠ ld → (B i).role = .free → (B i).lab = l → (B m₀).id ≤ (B i).id) :
    Mid S₀ S' l (· = ld) (fun i => if i = i₀ then { B i with trip := 3 } else
      if some i = m then stlReg (B i).id l N 0 (B i₀).rec1 else B i) P (T + 1) 6 := by
  have hld0 : S.role ld ≠ .neu := by rcases hrole with h | ⟨h, -⟩ <;> rw [h] <;> decide
  -- own robots with a command: only `ld`
  have hown : ∀ j, j ≠ ld → (S.role j = .lead ∨ S.role j = .stl) → (S.reg j).lab = l →
      (S.reg j).cmd = .no ∧ (S.role j = .stl) := by
    intro j hj h3 h4
    rcases h3 with h3 | h3
    · exact (hM.not_lead j hj h3 h4).elim
    · refine ⟨?_, h3⟩
      rcases hM.quiet hC j hj (by rw [h3]; decide) h4 with h | h
      · exact h
      · rw [h3] at h; cases h
  have htrip : ∀ j, S.role j = .stl → (S.reg j).lab = l → (S.reg j).trip ≠ 1 := by
    intro j h3 h4
    by_cases hj : j = ld
    · rcases hrole with h | h
      · rw [hj, h] at h3; cases h3
      · rw [hj, h.2.2.1]; decide
    · obtain ⟨h9, h10⟩ := hM.of_stl j hj h3 h4
      rw [(hM.stl j hj h9 h10).1]
      exact (hC.stl j hj h9 h10).trip_ne
  have hm0 : some i₀ ≠ m := by
    intro h
    have := (hm i₀ h.symm).2.1
    rw [hi2] at this; cases this
  refine ⟨fun i hX h3 h4 => ?_, fun i hX h3 h4 => ?_, ?_⟩
  · by_cases h5 : i = i₀
    · subst h5
      simp only [ite_true] at h3 h4 ⊢
      obtain ⟨co, hco, hreg, hpos⟩ := hR.step i
      have hc := hco.good hg
      obtain ⟨h5, h6⟩ := hM.stl i hX hi2 hi3
      have hstl : (S.reg i).role = .stl := by rw [h5]; exact hi2
      unfold outOf at hreg hpos
      rw [core_stl ((hg i).stl hstl) hc h1 h2, hr, h5] at hreg hpos
      have hrp := And.intro hreg hpos
      clear hreg hpos
      rw [settler_unpair (hC.stl i hX hi2 hi3) hi4 ?_ ?_] at hrp
      · obtain ⟨hreg, hpos⟩ := hrp
        refine ⟨hreg, ?_⟩
        rw [hpos, h6, goTo_congr hG]
        simp only [midPos, hi4, ite_true]
        rfl
      · intro b' hb' h7 h8 h9 h10 h11
        obtain ⟨j, -, -, rfl⟩ := hco.mem.1 hb'
        by_cases hj : j = ld
        · rw [hj]; exact hcmd
        · exact absurd (hown j hj h7 (h8.trans hi3)).1 h9
      · refine ⟨S.reg ld, hco.mem.2 ⟨ld, fun h => hX h.symm, ?_, rfl⟩, ?_, hlab.trans hi3.symm, hcmd⟩
        · rw [hpld, h6, hi5]
        · rcases hrole with h | h
          · exact Or.inl h
          · exact Or.inr h.1
    · simp only [h5, ite_false] at h3 h4 ⊢
      by_cases h6 : some i = m
      · simp only [h6, ite_true]
        obtain ⟨h7, h8, h9, h10⟩ := hm i h6.symm
        obtain ⟨co, hco, hreg, hpos⟩ := hR.step i
        have hc := hco.good hg
        obtain ⟨h11, h12⟩ := hM.free i hX h8 h9
        obtain ⟨hb1, hb2, hb3⟩ := hC.free i hX h8 h9
        have hPi := (hfree i hX h8 h9).1
        have hfr : (S.reg i).role = .free := by rw [h11]; exact h8
        have hsize : (B i).N = N := by
          have := ((hg i).free hfr).2.1
          rw [h11] at this; exact this
        have hlead : S.role ld = .lead := by
          rcases hrole with h | h
          · exact h
          · rw [h.2.1] at h6; cases h6
        obtain ⟨h13, h14⟩ := hM.stl i₀ hi1 hi2 hi3
        unfold outOf at hreg hpos
        rw [core_free ((hg i).free hfr) hc h1 h2, hr, h11] at hreg hpos
        have hrp := And.intro hreg hpos
        clear hreg hpos
        rw [free_settle (o := { B i with T := T }) (x := B i₀) hb1 hb2 hb3 (fun b hb => (good_cmd (hc b hb)).2)
          ?_ ?_ ?_ ?_ ?_] at hrp
        · obtain ⟨hreg, hpos⟩ := hrp
          constructor
          · rw [hreg]
            unfold midReg stlReg
            simp only [h9, hsize, Bool.false_eq_true, ite_false]
          · rw [hpos, h12]
            simp only [midPos, stlReg, Bool.false_eq_true, ite_false]
            rfl
        · intro b' hb' h15 h16
          obtain ⟨j, -, -, rfl⟩ := hco.mem.1 hb'
          by_cases hj : j = ld
          · rw [hj]; exact hcmd
          · exact (hM.not_lead j hj h15 (h16.trans h9)).elim
        · exact ⟨S.reg ld, hco.mem.2 ⟨ld, fun h => hX h.symm, by rw [hpld, h12, hPi], rfl⟩, hlead,
            hlab.trans h9.symm⟩
        · unfold minFree
          rw [Bool.not_eq_true', List.any_eq_false]
          intro c hc'
          obtain ⟨j, hj1, -, rfl⟩ := hco.mem.1 hc'
          simp only [mate, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_and]
          rintro ⟨⟨h15, h16⟩, -⟩ h17
          have hj : j ≠ ld := by
            intro h; unfold Snap.role at hlead; rw [h, hlead] at h15; cases h15
          obtain ⟨h18, h19⟩ := hM.of_free j hj h15 (h16.trans h9)
          have h20 := h10 j hj h18 h19
          rw [(hM.free j hj h18 h19).1] at h17
          have h17 : (B j).id < (B i).id := h17
          omega
        · intro c hc' h15 h16 h17
          obtain ⟨j, -, hj2, rfl⟩ := hco.mem.1 hc'
          have hj : j ≠ ld := by
            intro h; unfold Snap.role at hlead; rw [h, hlead] at h15; cases h15
          obtain ⟨h18, h19⟩ := hM.of_stl j hj h15 (h16.trans h9)
          obtain ⟨h20, h21⟩ := hM.stl j hj h18 h19
          have h22 : (B j).two = true := by
            by_contra h
            rw [h20] at h17
            simp only [midReg, h] at h17
            rw [(hC.stl j hj h18 h19).here] at h17
            simp at h17
          have h23 := huniq j hj h18 h19 h22 (by rw [← h21, hj2, h12, hPi])
          rw [h20, h23]; rfl
        · refine ⟨S.reg i₀, hco.mem.2 ⟨i₀, fun h => h5 h.symm, by rw [h14, hi5, h12, hPi], rfl⟩, ?_⟩
          rw [h13]
          exact ⟨hi2, hi3.trans h9.symm, by simp [midReg, hi4, hereAt]⟩
      · simp only [h6, ite_false] at h3 h4 ⊢
        obtain ⟨co, hco, hreg, hpos⟩ := hR.step i
        have hc := hco.good hg
        obtain ⟨h7, h8⟩ := hM.stl i hX h3 h4
        have hb := hC.stl i hX h3 h4
        have hstl : (S.reg i).role = .stl := by rw [h7]; exact h3
        have hq : QuietS (B i).lab 5 (B i).two co := by
          intro b' hb'
          obtain ⟨j, -, hj2, rfl⟩ := hco.mem.1 hb'
          refine ⟨(good_cmd (hg j)).2, fun h9 h10 => ?_, fun h9 h10 => htrip j h10 (h9.trans h4)⟩
          by_cases hj : j = ld
          · refine Or.inr (Or.inr ⟨by rw [hj]; exact hcmd, fun h11 => ?_⟩)
            exact absurd (huniq i hX h3 h4 h11 (by rw [← h8, ← hj2, hj, hpld])) h5
          · exact Or.inl (hown j hj h10 (h9.trans h4)).1
        unfold outOf at hreg hpos
        rw [core_stl ((hg i).stl hstl) hc h1 h2, hr, h7] at hreg hpos
        cases htw : (B i).two with
        | true =>
          rw [htw] at hq
          rw [settler_two hb htw (by omega) hq] at hreg hpos
          refine ⟨hreg, ?_⟩
          rw [hpos, h8, goTo_congr hG]
          simp only [midPos, htw, ite_true]
          rfl
        | false =>
          rw [htw] at hq
          have h9 : midReg (B i) T 5 = { B i with T := T } := by simp [midReg, htw]
          rw [h9] at hreg hpos
          rw [settler_one (a := { B i with T := T }) (T := T) (N := N) hb.size rfl (by omega) htw
            (by have := hb.trip; rw [htw] at this; exact this) h3 hq] at hreg hpos
          have h10 : (({ B i with T := T } : Reg).cmd != .no) = false := by simp [hb.cmd]
          rw [h10] at hreg
          constructor
          · rw [hreg]
            unfold midReg
            simp only [htw, Bool.false_eq_true, ite_false, Bool.false_and]
          · rw [hpos, h8]
            simp only [midPos, htw, Bool.false_eq_true, ite_false]
            rfl
  · by_cases h5 : i = i₀
    · subst h5
      simp only [ite_true] at h3
      have h3 : (B i).role = .free := h3
      rw [hi2] at h3; cases h3
    · simp only [h5, ite_false] at h3 h4 ⊢
      by_cases h6 : some i = m
      · simp only [h6, ite_true] at h3; cases h3
      · simp only [h6, ite_false] at h3 h4 ⊢
        obtain ⟨m₀, hm₀⟩ : ∃ m₀, m = some m₀ := by
          cases hmm : m with
          | none => exact absurd hmm (hfree i hX h3 h4).2
          | some m₀ => exact ⟨m₀, rfl⟩
        obtain ⟨g1, g2, g3, g4⟩ := hm m₀ hm₀
        obtain ⟨co, hco, hreg, hpos⟩ := hR.step i
        have hc := hco.good hg
        obtain ⟨h11, h12⟩ := hM.free i hX h3 h4
        obtain ⟨hb1, hb2, hb3⟩ := hC.free i hX h3 h4
        have hPi := (hfree i hX h3 h4).1
        have hfr : (S.reg i).role = .free := by rw [h11]; exact h3
        obtain ⟨g5, g6⟩ := hM.free m₀ g1 g2 g3
        have hne : m₀ ≠ i := fun h => h6 (by rw [hm₀, h])
        have hlt : (B m₀).id < (B i).id := by
          refine lt_of_le_of_ne (g4 i hX h3 h4) fun h => hne (hid m₀ i ?_)
          rw [g5, h11]; exact h
        have hnm : minFree { B i with T := T } co = false := by
          unfold minFree
          rw [Bool.not_eq_false', List.any_eq_true]
          refine ⟨S.reg m₀, hco.mem.2 ⟨m₀, hne, ?_, rfl⟩, ?_⟩
          · rw [g6, (hfree m₀ g1 g2 g3).1, h12, hPi]
          · rw [g5]
            simp [mate, g2, g3, h4, (hC.free m₀ g1 g2 g3).1, hlt]
        unfold outOf at hreg hpos
        rw [core_free ((hg i).free hfr) hc h1 h2, hr, h11] at hreg hpos
        rw [free_quiet' (o := { B i with T := T }) hb1 hb2 hb3 (by omega) (fun b hb => (good_cmd (hc b hb)).2) hnm] at hreg hpos
        exact ⟨hreg, hpos.trans h12⟩
  · intro i hX h3 h4
    have h5 := mid_back hR hg h1 h2 hM (by
      intro j hj _ _ h; rw [hj, hcmd] at h; cases h) i hX h3 h4
    by_cases h6 : i = i₀
    · simp only [h6, ite_true]; exact ⟨hi3, Or.inl hi2⟩
    · simp only [h6, ite_false]
      by_cases h7 : some i = m
      · simp only [h7, ite_true]; exact ⟨rfl, Or.inl rfl⟩
      · simp only [h7, ite_false]; exact h5
end


/-! ## The leader in the rounds of a slot -/

/-- In round `r` a leader with the register `Y` only waits, unless it reads a record. -/
def Waits (Y : Reg) (r : ℕ) : Prop :=
  Y.role = .lead ∧ Y.carry = true ∧ Y.probe = 0 ∧ Y.claim = 0 ∧
    ((Y.mode = .idle) ∨ (Y.mode = .cover ∧ Y.wait = false ∧ Y.pend = false) ∨
      (Y.mode = .ret ∧ (Y.dep ≠ 0 ∨ r ≠ 0)) ∨ Y.mode = .uncover)

theorem rd_got {a : Reg} {co : List Reg} {r : ℕ} (h : a.got = true ∨ (r ≠ 0 ∧ r ≠ 4)) :
    rd a co r = none := by
  unfold rd
  rw [ite_eq_right]
  rcases h with h | h <;> simp [h]

theorem leadStart_eq {Y : Reg} {N T : ℕ} (hN : Y.N = N) (hT : Y.T = T) (h1 : T < L0 N)
    (h2 : Y.mode = .idle → T ≠ G0 N) : leadStart Y = Y := by
  unfold leadStart
  rw [ite_eq_right, ite_eq_right]
  · rw [hN, hT]; simp; omega
  · rw [hN, hT]
    simp only [Bool.and_eq_true, beq_iff_eq, not_and]
    exact fun h3 h4 => h2 h4 h3

section
variable {deg : ℕ} {rv : ℕ → ℕ} {Y : Reg} {co : List Reg} {r N T : ℕ}

theorem leader_wait (hN : Y.N = N) (hT : Y.T = T) (h1 : T < L0 N) (h2 : Y.mode = .idle → T ≠ G0 N)
    (hr : r < 7) (hw : Waits Y r) (hrd : Y.mode = .idle ∨ rd Y co r = none) : leader deg rv Y co r = (Y, none) := by
  obtain ⟨-, -, h3, h4, h5⟩ := hw
  unfold leader
  rw [ite_eq_right (by simp [h3]), ite_eq_right (by simp; omega)]
  dsimp only
  rw [leadStart_eq hN hT h1 h2]
  rw [ite_eq_right (by simp [h4]), ite_eq_right (by simp [h4])]
  have hrd : Y.mode ≠ .idle → rd Y co r = none := fun g => hrd.resolve_left g
  rcases h5 with h5 | ⟨h5, h6, -⟩ | ⟨h5, h6⟩ | h5
  · rw [h5]; dsimp only; unfold linkStep; rw [h5]
  · rw [h5]; dsimp only; unfold coverStep; rw [hrd (by rw [h5]; decide)]; simp [h6]
  · rw [h5]; dsimp only; unfold retStep; rw [hrd (by rw [h5]; decide), ite_eq_right]
    simp only [Bool.and_eq_true, beq_iff_eq, not_and]
    rcases h6 with h6 | h6
    · exact fun h => absurd h h6
    · exact fun _ => h6
  · rw [h5]; dsimp only; unfold uncoverStep; rw [hrd (by rw [h5]; decide)]

/-- The register of a leader after round 7. -/
def endLead (Y : Reg) : Reg :=
  { Y with dep := newDep Y, mv := none, cmd := .no, dmv := 0, got := false }

theorem leader_end (hw : Waits Y 7) : leader deg rv Y co 7 = (endLead Y, Y.mv) := by
  obtain ⟨-, -, h3, h4, h5⟩ := hw
  unfold leader
  rw [ite_eq_right (by simp [h3]), ite_eq_left (by rfl), ite_eq_right (by simp [h3])]
  have h6 : (Y.mode == Mode.cover && Y.pend) = false := by
    rcases h5 with h5 | ⟨h5, -, h6⟩ | ⟨h5, -⟩ | h5
    · rw [h5]; rfl
    · rw [h6]; simp
    · rw [h5]; rfl
    · rw [h5]; rfl
  unfold endLead
  cases hmv : Y.mv <;> simp [h4, h6]

theorem leader_ret {h : Reg} (hN : Y.N = N) (hT : Y.T = T) (h1 : T < L0 N) (hr : r < 7)
    (hp : Y.probe = 0) (hc : Y.claim = 0) (hm : Y.mode = .ret) (hd : Y.dep ≠ 0)
    (hrd : rd Y co r = some h) : leader deg rv Y co r =
      ({ Y with got := true, mv := (recHere h).par, dmv := 2 }, none) := by
  unfold leader
  rw [ite_eq_right (by simp [hp]), ite_eq_right (by simp; omega)]
  dsimp only
  rw [leadStart_eq hN hT h1 (by rw [hm]; exact fun h => by cases h)]
  rw [ite_eq_right (by simp [hc]), ite_eq_right (by simp [hc]), hm]
  dsimp only
  unfold retStep
  rw [hrd, ite_eq_right (by simp [hd])]
  simp only [hm]

/-- The register with which UNCOVER begins the slot: `ret` at the root becomes `uncover`. -/
def unStart (Y : Reg) : Reg :=
  if Y.mode = .ret ∧ Y.dep = 0 then { startTour Y .uncover with got := false } else Y

theorem leader_unc (hN : Y.N = N) (hT : Y.T = T) (h1 : T < L0 N) (hr : r < 7)
    (hp : Y.probe = 0) (hc : Y.claim = 0)
    (hm : Y.mode = .uncover ∨ (Y.mode = .ret ∧ Y.dep = 0 ∧ r = 0)) :
    leader deg rv Y co r = (uncoverStep (unStart Y) co r, none) := by
  unfold leader
  rw [ite_eq_right (by simp [hp]), ite_eq_right (by simp; omega)]
  dsimp only
  rw [leadStart_eq hN hT h1 (by
    rcases hm with hm | ⟨hm, -⟩ <;> rw [hm] <;> exact fun h => by cases h)]
  rw [ite_eq_right (by simp [hc]), ite_eq_right (by simp [hc])]
  rcases hm with hm | ⟨hm, hd, hr0⟩
  · rw [hm]; unfold unStart; rw [ite_eq_right (by rw [hm]; exact fun h => by cases h.1)]
  · rw [hm]; dsimp only
    unfold retStep unStart
    rw [ite_eq_left (by simp [hd, hr0]), ite_eq_left ⟨hm, hd⟩]

/-- What UNCOVER does at a node with the settled robot `h`, if it does not settle there. -/
def visitRes (Y h : Reg) : Reg :=
  match tourStep (if h.here = 2 then issue { Y with got := true } .unpair none none none
      else { Y with got := true }) (recHere h) with
  | some b => b
  | none =>
    if Y.ev = .quota then
      { startTour (if h.here = 2 then issue { Y with got := true } .unpair none none none
        else { Y with got := true }) .cover with ev := .no, pend := false, plen := 0 }
    else { (if h.here = 2 then issue { Y with got := true } .unpair none none none
        else { Y with got := true }) with mode := .idle }

/-- The leader settles at a second home. -/
def settleRes (Y h : Reg) : Reg :=
  { stlReg Y.id Y.lab Y.N Y.T (recHere h) with cmd := .unpair }

theorem uncover_none (hrd : rd Y co r = none) : uncoverStep Y co r = Y := by
  unfold uncoverStep; rw [hrd]

theorem uncover_visit {h : Reg} (hrd : rd Y co r = some h)
    (hf : h.here = 2 → nfree { Y with got := true } co ≠ 0) :
    uncoverStep Y co r = visitRes Y h := by
  unfold uncoverStep visitRes
  rw [hrd]
  dsimp only
  rw [ite_eq_right]
  · by_cases h1 : h.here = 2
    · simp only [h1, beq_self_eq_true, ite_true]
      split
      · rename_i heq; rw [heq]
      · rename_i heq; rw [heq]
        by_cases h2 : Y.ev = .quota
        · simp [issue, h2]
        · simp [issue, h2]
    · have h2 : (h.here == 2) = false := by simp [h1]
      simp only [h2, h1, Bool.false_eq_true, ite_false]
      split
      · rename_i heq; rw [heq]
      · rename_i heq; rw [heq]
        by_cases h2 : Y.ev = .quota <;> simp [h2]
  · simp only [Bool.and_eq_true, beq_iff_eq, not_and]
    exact hf

theorem uncover_settle {h : Reg} (hrd : rd Y co r = some h) (h1 : h.here = 2)
    (hf : nfree { Y with got := true } co = 0) : uncoverStep Y co r = settleRes Y h := by
  unfold uncoverStep settleRes
  rw [hrd]
  dsimp only
  rw [ite_eq_left (by simp [h1, hf])]
  rfl

theorem visitRes_T (h : Reg) (t : ℕ) :
    visitRes { Y with T := t } h = { visitRes Y h with T := t } := by
  unfold visitRes tourStep
  by_cases h1 : h.here = 2
  · simp only [h1, ite_true, issue]
    cases (if Y.down = true then (recHere h).kid else Y.nx) with
    | some p => rfl
    | none =>
      dsimp only
      by_cases h2 : Y.dep = 0
      · simp only [h2, beq_self_eq_true, ite_true]; split <;> rfl
      · simp only [beq_eq_false_iff_ne.2 h2, Bool.false_eq_true, ite_false]; rfl
  · simp only [h1, ite_false]
    cases (if Y.down = true then (recHere h).kid else Y.nx) with
    | some p => rfl
    | none =>
      dsimp only
      by_cases h2 : Y.dep = 0
      · simp only [h2, beq_self_eq_true, ite_true]; split <;> rfl
      · simp only [beq_eq_false_iff_ne.2 h2, Bool.false_eq_true, ite_false]; rfl

theorem unStart_T (t : ℕ) : unStart { Y with T := t } = { unStart Y with T := t } := by
  unfold unStart; split <;> rfl
end

/-! ## The state of a tree with its leader before round `r` -/

/-- The tree `l` before round `r`: the leader `ld` stands at `b` with the register `Y`. -/
structure St (S₀ S : Snap n D k) (l : ℕ) (ld : Fin k) (B : Fin k → Reg) (P : Fin k → Fin n)
    (b : Fin n) (T r : ℕ) (Y : Reg) : Prop where
  mid : Mid S₀ S l (· = ld) B P T r
  reg : S.reg ld = { Y with T := T }
  pos : S.pos ld = b
  lab : Y.lab = l

section
variable {sn : ℕ → Snap n D k} {N T₀ l r : ℕ} {ld : Fin k} {B : Fin k → Reg} {P : Fin k → Fin n}
  {b : Fin n} {Y Y' : Reg}

/-- One of the rounds 0 to 6, for a leader that does not move. -/
theorem lead_step (hsn : SlotRun sn N T₀) (hr : r < 7)
    (h : St (sn 0) (sn r) l ld B P b (T₀ + r) r Y) (hC : Cast N l (· = ld) B)
    (hrole : Y.role = .lead) (hcmd : Y.cmd = .no ∨ (Y.cmd = .unpair ∧ 6 ≤ r)) (hlab : Y'.lab = l)
    (hid : Y'.id = Y.id)
    (hY : ∀ co, CoOf (sn r) ld co → ∀ deg rv, leader deg rv { Y with T := T₀ + r } co r =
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
    refine ⟨hcmd, fun h4 => ?_⟩
    have h4 : Y.role = .stl := h4
    rw [hrole] at h4; cases h4
  all_goals
    have a1 : G0 N ≤ T₀ + r := by omega
    have a2 : T₀ + r + 1 < L0 N := by omega
    obtain ⟨co, hco, hreg, hpos⟩ := hR.step ld
    have hl : ((sn r).reg ld).role = .lead := by rw [h.reg]; exact hrole
    unfold outOf at hreg hpos
    rw [core_lead (T := T₀ + r) (N := N) ((hg ld).lead hl) a1 a2, hr', h.reg, hY co hco] at hreg hpos
  · rw [hreg]
    change ({ Y' with T := T₀ + r + 1, id := Y.id } : Reg) = _
    rw [← hid]; rfl
  · exact hpos.trans h.pos

/-- A round in which the leader waits. -/
theorem wait_step (hsn : SlotRun sn N T₀) (hr : r < 7)
    (h : St (sn 0) (sn r) l ld B P b (T₀ + r) r Y) (hC : Cast N l (· = ld) B)
    (hw : Waits Y r) (hN : Y.N = N) (hcmd : Y.cmd = .no ∨ (Y.cmd = .unpair ∧ 6 ≤ r))
    (hid : Y.mode = .idle → T₀ + r ≠ G0 N)
    (hrd : ∀ co, CoOf (sn r) ld co → Y.mode = .idle ∨ rd { Y with T := T₀ + r } co r = none) :
    St (sn 0) (sn (r + 1)) l ld B P b (T₀ + (r + 1)) (r + 1) Y := by
  have h2 := hsn.hi
  exact lead_step hsn hr h hC hw.1 hcmd h.lab rfl fun co hco deg rv =>
    leader_wait (Y := { Y with T := T₀ + r }) (T := T₀ + r) hN rfl (by omega) hid hr hw (hrd co hco)

/-- **The tree at the end of a slot**: the settled robots have the registers `E` and are where they
were; the leader and the unsettled robots have moved together. -/
structure Slot8 (S S' : Snap n D k) (l : ℕ) (ld : Fin k) (b : Fin n) (E : Fin k → Reg) (T : ℕ)
    (Y : Reg) : Prop where
  stl : ∀ i, i ≠ ld → (E i).role = .stl → (E i).lab = l →
    S'.reg i = { E i with T := T } ∧ S'.pos i = S.pos i
  free : ∀ i, i ≠ ld → (E i).role = .free → (E i).lab = l →
    S'.reg i = { E i with T := T } ∧ S'.pos i = goTo S b Y.mv
  back : ∀ i, i ≠ ld → S'.role i ≠ .neu → (S'.reg i).lab = l →
    (E i).lab = l ∧ ((E i).role = .stl ∨ (E i).role = .free)
  lead : S'.reg ld = { endLead Y with T := T } ∧ S'.pos ld = goTo S b Y.mv

/-- The ways of the coverers. -/
def Ways (S : Snap n D k) (l : ℕ) (ld : Fin k) (B : Fin k → Reg) (P : Fin k → Fin n) : Prop :=
  ∀ i, i ≠ ld → (B i).role = .stl → (B i).lab = l → (B i).two = true →
    (B i).plen ≤ 3 ∧ ∃ u, pathEnd S (P i) (outs (B i)) = some u ∧
      pathEnd S u (backs (B i)) = some (P i)

theorem Ways.home {S : Snap n D k} (h : Ways S l ld B P) (i : Fin k) (h1 : i ≠ ld)
    (h2 : (B i).role = .stl) (h3 : (B i).lab = l) : midPos S (B i) (P i) 8 = P i := by
  unfold midPos
  split
  · rename_i h4
    obtain ⟨h5, u, h6, h7⟩ := h i h1 h2 h3 h4
    exact tripPos_back h5 (tripPos_out h5 h6).2 h7
  · rfl

theorem endReg_role (a : Reg) : (endReg a).role = a.role ∧ (endReg a).lab = a.lab := by
  unfold endReg; split <;> exact ⟨rfl, rfl⟩

theorem endReg_free {a : Reg} (h : a.role = .free) : endReg a = a := by
  unfold endReg; rw [ite_eq_right]; simp [h]

/-- The rounds from `r` to 7, in which the leader only waits and then moves. -/
theorem slot_tail (hsn : SlotRun sn N T₀) (hC : Cast N l (· = ld) B) (hW : Ways (sn 0) l ld B (sn 0).pos)
    (hf2 : ∀ i, i ≠ ld → (B i).role = .free → (B i).lab = l →
      (sn 0).pos i = b)
    (hN : Y.N = N) (hgot : Y.got = true ∨ Y.mode = .idle) (hcar : ∀ r, 0 < r → Waits Y r)
    (hcmd : Y.cmd = .no ∨ (Y.cmd = .unpair ∧ 6 ≤ r)) (hr0 : 0 < r) :
    ∀ m, r + m = 7 → St (sn 0) (sn r) l ld B (sn 0).pos b (T₀ + r) r Y →
      Slot8 (sn 0) (sn 8) l ld b (fun i => endReg (B i)) (T₀ + 8) Y := by
  intro m
  induction m generalizing r with
  | succ m ih =>
    intro hm h
    have h1 := hsn.lo
    refine ih (r := r + 1) ?_ (by omega) (by omega) ?_
    · rcases hcmd with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.1, by omega⟩
    · exact wait_step hsn (by omega) h hC (hcar r hr0) hN hcmd (fun _ => by omega)
        fun co _ => hgot.elim (fun g => Or.inr (rd_got (Or.inl g))) Or.inl
  | zero =>
    intro hm h
    obtain rfl : r = 7 := by omega
    have h1 := hsn.lo
    have h2 := hsn.hi
    have h3 := hsn.div
    have hg := hsn.goods 7 (by omega)
    have hr' : (T₀ + 7) % 8 = 7 := by omega
    have hR := hsn.round 7 (by omega)
    have hG := hsn.graph 7 (by omega)
    have hw := hcar 7 (by omega)
    have hrole : (sn 7).role ld = .lead := by unfold Snap.role; rw [h.reg]; exact hw.1
    have hlab : ((sn 7).reg ld).lab = l := by rw [h.reg]; exact h.lab
    have hS : Still (sn 7) l (· = ld) 7 := by
      intro i hi _ _
      subst hi
      refine ⟨?_, fun h4 => by rw [hrole] at h4; cases h4⟩
      rw [h.reg]; exact hcmd
    refine ⟨fun i hi h4 h5 => ?_, fun i hi h4 h5 => ?_, fun i hi h4 h5 => ?_, ?_⟩
    · rw [(endReg_role _).1] at h4
      rw [(endReg_role _).2] at h5
      obtain ⟨h6, h7⟩ := mid_stl hR hG hg (by omega) (by omega) hr' h.mid hC hS i hi h4 h5
      rw [ite_eq_left rfl] at h6
      exact ⟨h6, h7.trans (hW.home i hi h4 h5)⟩
    · rw [(endReg_role _).1] at h4
      rw [(endReg_role _).2] at h5
      have h8 := endReg_free h4
      have h9 := hf2 i hi h4 h5
      obtain ⟨h6, h7⟩ := mid_free_end (q := Y.mv) hR hG hg (by omega) (by omega) hr' h.mid hC hS i hi
        h4 h5 (by
          intro j hj _ _
          subst hj
          rw [h.reg]; exact ⟨hw.2.2.1, hw.2.2.2.1, hw.2.1, rfl⟩)
        ⟨ld, rfl, hrole, hlab, h.pos.trans h9.symm⟩
      dsimp only
      rw [h8, h6, h7, h9]
      exact ⟨rfl, rfl⟩
    · rw [(endReg_role _).1, (endReg_role _).2]
      refine mid_back hR hg (by omega) (by omega) h.mid (fun j hj _ _ => ?_) i hi h4 h5
      subst hj
      rw [h.reg]
      change Y.cmd ≠ _
      rcases hcmd with h | h
      · rw [h]; decide
      · rw [h.1]; decide
    · obtain ⟨co, hco, hreg, hpos⟩ := hR.step ld
      unfold outOf at hreg hpos
      rw [core_lead ((hg ld).lead hrole) (by omega) (by omega), hr', h.reg,
        leader_end (Y := { Y with T := T₀ + 7 }) hw] at hreg hpos
      refine ⟨hreg, ?_⟩
      rw [hpos, h.pos, goTo_congr hG]

/-- The registers after `unpair`: the coverer `i₀` gives up its second home, and `m` has it. -/
def hitReg (l N : ℕ) (B : Fin k → Reg) (i₀ : Fin k) (m : Option (Fin k)) (i : Fin k) : Reg :=
  if i = i₀ then { B i with trip := 3 } else
    if some i = m then stlReg (B i).id l N 0 (B i₀).rec1 else B i

theorem hit_cast {i₀ : Fin k} {m : Option (Fin k)} (hC : Cast N l (· = ld) B)
    (h1 : i₀ ≠ ld) (h2 : (B i₀).role = .stl) (h3 : (B i₀).lab = l) (h4 : (B i₀).two = true) :
    Cast N l (· = ld) (hitReg l N B i₀ m) := by
  unfold hitReg
  refine ⟨fun i hi h5 h6 => ?_, fun i hi h5 h6 => ?_⟩
  · dsimp only at h5 h6 ⊢
    by_cases h7 : i = i₀
    · subst h7
      simp only [ite_true]
      have h := hC.stl i h1 h2 h3
      exact ⟨h2, h.walk, h.here, h.cmd, by simp [h4], fun _ => Or.inr rfl, h.size⟩
    · simp only [h7, ite_false] at h5 h6 ⊢
      by_cases h8 : some i = m
      · simp only [h8, ite_true]
        exact ⟨rfl, rfl, rfl, rfl, by simp [stlReg], fun h => by simp [stlReg] at h, rfl⟩
      · simp only [h8, ite_false] at h5 h6 ⊢
        exact hC.stl i hi h5 h6
  · dsimp only at h5 h6 ⊢
    by_cases h7 : i = i₀
    · subst h7
      simp only [ite_true] at h5
      rw [show ({ B i with trip := 3 } : Reg).role = (B i).role from rfl, h2] at h5; cases h5
    · simp only [h7, ite_false] at h5 h6 ⊢
      by_cases h8 : some i = m
      · simp only [h8, ite_true] at h5; cases h5
      · simp only [h8, ite_false] at h5 h6 ⊢
        exact hC.free i hi h5 h6

/-- In round 0 or 4 the leader reads the record of the settled robot `i` of its tree at its node. -/
theorem St.rd_own {S₀ S : Snap n D k} {T : ℕ} (h : St S₀ S l ld B P b T r Y) (hC : Cast N l (· = ld) B)
    (hr : r = 0 ∨ r = 4) (hgot : Y.got = false) (_ : Y.role = .lead) (i : Fin k) (h1 : i ≠ ld)
    (h2 : (B i).role = .stl) (h3 : (B i).lab = l) (h4 : midPos S₀ (B i) (P i) r = b)
    (huniq : ∀ i', i' ≠ ld → (B i').role = .stl → (B i').lab = l → midPos S₀ (B i') (P i') r = b →
      i' = i) {co : List Reg} (hco : CoOf S ld co) (t : ℕ) :
    rd { Y with T := t } co r = some (midReg (B i) T r) := by
  unfold rd
  rw [ite_eq_left (by rcases hr with hr | hr <;> simp [hr, hgot])]
  obtain ⟨h5, h6⟩ := h.mid.stl i h1 h2 h3
  cases hf : co.find? fun b => holder b && b.lab == ({ Y with T := t } : Reg).lab with
  | none =>
    exfalso
    rw [List.find?_eq_none] at hf
    refine hf (S.reg i) (hco.mem.2 ⟨i, h1, by rw [h6, h4, h.pos], rfl⟩) ?_
    have hb := hC.stl i h1 h2 h3
    have h7 : hereAt r ≠ 0 := by rcases hr with hr | hr <;> rw [hr] <;> decide
    rw [h5]
    have h8 : (midReg (B i) T r).here ≠ 0 := by
      unfold midReg; dsimp only; split
      · exact h7
      · rw [hb.here]; decide
    have h9 : (midReg (B i) T r).role = .stl := h2
    have h10 : (midReg (B i) T r).walk = false := hb.walk
    have h11 : (midReg (B i) T r).lab = Y.lab := h3.trans h.lab.symm
    simp [holder, h8, h9, h10, h11]
  | some c =>
    have h7 := List.find?_some hf
    obtain ⟨j, hj1, hj2, rfl⟩ := hco.mem.1 (List.mem_of_find?_eq_some hf)
    simp only [holder, Bool.and_eq_true, beq_iff_eq] at h7
    obtain ⟨h8, h9⟩ := h.mid.of_stl j hj1 h7.1.1.1 (h7.2.trans h.lab)
    obtain ⟨h10, h11⟩ := h.mid.stl j hj1 h8 h9
    have := huniq j hj1 h8 h9 (by rw [← h11, hj2, h.pos])
    rw [h10, this]

/-- There is nothing to read if no settled robot of the tree is at the node. -/
theorem St.rd_none {S₀ S : Snap n D k} {T : ℕ} (h : St S₀ S l ld B P b T r Y)
    (hno : ∀ i', i' ≠ ld → (B i').role = .stl → (B i').lab = l → midPos S₀ (B i') (P i') r ≠ b)
    {co : List Reg} (hco : CoOf S ld co) (t : ℕ) : rd { Y with T := t } co r = none := by
  unfold rd
  split
  · rw [List.find?_eq_none]
    intro c hc h7
    obtain ⟨j, hj1, hj2, rfl⟩ := hco.mem.1 hc
    simp only [holder, Bool.and_eq_true, beq_iff_eq] at h7
    obtain ⟨h8, h9⟩ := h.mid.of_stl j hj1 h7.1.1.1 (h7.2.trans h.lab)
    obtain ⟨h10, h11⟩ := h.mid.stl j hj1 h8 h9
    exact hno j hj1 h8 h9 (by rw [← h11, hj2, h.pos])
  · rfl

/-- The leader counts no unsettled robot iff there is none at its node. -/
theorem St.nfree_zero {S₀ S : Snap n D k} {T : ℕ} (h : St S₀ S l ld B P b T r Y)
    (hC : Cast N l (· = ld) B) {co : List Reg} (hco : CoOf S ld co) {a : Reg} (ha : a.lab = l) :
    nfree a co = 0 ↔ ∀ i, i ≠ ld → (B i).role = .free → (B i).lab = l → P i ≠ b := by
  unfold nfree
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  constructor
  · intro h1 i h2 h3 h4 h5
    obtain ⟨h6, h7⟩ := h.mid.free i h2 h3 h4
    refine h1 (S.reg i) (hco.mem.2 ⟨i, h2, by rw [h7, h5, h.pos], rfl⟩) ?_
    rw [h6]
    simp [mate, h3, h4, ha, (hC.free i h2 h3 h4).1]
  · intro h1 c hc h2
    obtain ⟨j, hj1, hj2, rfl⟩ := hco.mem.1 hc
    simp only [mate, Bool.and_eq_true, beq_iff_eq] at h2
    obtain ⟨h3, h4⟩ := h.mid.of_free j hj1 h2.1.1 (h2.1.2.trans ha)
    exact h1 j hj1 h3 h4 (by rw [← (h.mid.free j hj1 h3 h4).2, hj2, h.pos])

/-! ## The slot of a tree in the modes RET and UNCOVER -/

/-- **The leader reads a first home** in round 0. -/
theorem slot_first {Y₀ : Reg} (hsn : SlotRun sn N T₀) (hC : Cast N l (· = ld) B)
    (hW : Ways (sn 0) l ld B (sn 0).pos)
    (hf2 : ∀ i, i ≠ ld → (B i).role = .free → (B i).lab = l →
      (sn 0).pos i = b)
    (h0 : St (sn 0) (sn 0) l ld B (sn 0).pos b T₀ 0 Y₀) (hrole : Y₀.role = .lead) (hc0 : Y₀.cmd = .no)
    (hN : Y.N = N) (hlab : Y.lab = l) (hid : Y.id = Y₀.id) (hgot : Y.got = true) (hc : Y.cmd = .no)
    (hw : ∀ r, 0 < r → Waits Y r)
    (hY : ∀ co, CoOf (sn 0) ld co → ∀ deg rv, leader deg rv { Y₀ with T := T₀ } co 0 =
      ({ Y with T := T₀ }, none)) :
    Slot8 (sn 0) (sn 8) l ld b (fun i => endReg (B i)) (T₀ + 8) Y :=
  slot_tail (r := 1) hsn hC hW hf2 hN (Or.inl hgot) hw (Or.inl hc) (by omega) 6 (by omega)
    (lead_step (r := 0) hsn (by omega) h0 hC hrole (Or.inl hc0) hlab hid hY)

/-- The rounds 0 to 4 if the leader is at a second home: it reads in round 4. -/
theorem slot_to5 {Y₀ Z : Reg} (hsn : SlotRun sn N T₀) (hC : Cast N l (· = ld) B)
    (h0 : St (sn 0) (sn 0) l ld B (sn 0).pos b T₀ 0 Y₀) (hrole : Y₀.role = .lead) (hc0 : Y₀.cmd = .no)
    (hN : Z.N = N) (hlab : Z.lab = l) (hid : Z.id = Y₀.id) (hc : Z.cmd = .no)
    (hw : ∀ r, 0 < r → Waits Z r)
    (hZ : ∀ co, CoOf (sn 0) ld co → ∀ deg rv, leader deg rv { Y₀ with T := T₀ } co 0 =
      ({ Z with T := T₀ }, none))
    (hlab' : Y.lab = l) (hid' : Y.id = Z.id)
    (hY : St (sn 0) (sn 4) l ld B (sn 0).pos b (T₀ + 4) 4 Z → ∀ co, CoOf (sn 4) ld co → ∀ deg rv,
      leader deg rv { Z with T := T₀ + 4 } co 4 = ({ Y with T := T₀ + 4 }, none)) :
    St (sn 0) (sn 5) l ld B (sn 0).pos b (T₀ + 5) 5 Y := by
  have h1 := hsn.lo
  have s1 := lead_step (r := 0) hsn (by omega) h0 hC hrole (Or.inl hc0) hlab hid hZ
  have s2 := wait_step (r := 1) hsn (by omega) s1 hC (hw 1 (by omega)) hN (Or.inl hc)
    (fun _ => by omega) fun co _ => Or.inr (rd_got (Or.inr ⟨by omega, by omega⟩))
  have s3 := wait_step (r := 2) hsn (by omega) s2 hC (hw 2 (by omega)) hN (Or.inl hc)
    (fun _ => by omega) fun co _ => Or.inr (rd_got (Or.inr ⟨by omega, by omega⟩))
  have s4 := wait_step (r := 3) hsn (by omega) s3 hC (hw 3 (by omega)) hN (Or.inl hc)
    (fun _ => by omega) fun co _ => Or.inr (rd_got (Or.inr ⟨by omega, by omega⟩))
  exact lead_step (r := 4) hsn (by omega) s4 hC (hw 4 (by omega)).1 (Or.inl hc) hlab' hid' (hY s4)

theorem hit_ways {i₀ : Fin k} {m : Option (Fin k)} {S : Snap n D k} (h : Ways S l ld B P) :
    Ways S l ld (hitReg l N B i₀ m) P := by
  intro i h1 h2 h3 h4
  unfold hitReg at h2 h3 h4 ⊢
  by_cases h5 : i = i₀
  · simp only [h5, ite_true] at h2 h3 h4 ⊢
    exact h i₀ (h5 ▸ h1) h2 h3 h4
  · simp only [h5, ite_false] at h2 h3 h4 ⊢
    by_cases h6 : some i = m
    · simp only [h6, ite_true] at h4
      simp [stlReg] at h4
    · simp only [h6, ite_false] at h2 h3 h4 ⊢
      exact h i h1 h2 h3 h4

/-- **UNCOVER at the second home of `i₀`**: the unsettled robot `m` takes it over. -/
theorem slot_hit {i₀ m : Fin k} (hsn : SlotRun sn N T₀) (hC : Cast N l (· = ld) B)
    (hW : Ways (sn 0) l ld B (sn 0).pos)
    (hf2 : ∀ i, i ≠ ld → (B i).role = .free → (B i).lab = l →
      (sn 0).pos i = b)
    (hids : ∀ i j, ((sn 0).reg i).id = ((sn 0).reg j).id → i = j)
    (h5 : St (sn 0) (sn 5) l ld B (sn 0).pos b (T₀ + 5) 5 Y)
    (hN : Y.N = N) (hgot : Y.got = true) (hc : Y.cmd = .unpair) (hw : ∀ r, 0 < r → Waits Y r)
    (hi1 : i₀ ≠ ld) (hi2 : (B i₀).role = .stl) (hi3 : (B i₀).lab = l) (hi4 : (B i₀).two = true)
    (hi5 : midPos (sn 0) (B i₀) ((sn 0).pos i₀) 5 = b)
    (huniq : ∀ i, i ≠ ld → (B i).role = .stl → (B i).lab = l → (B i).two = true →
      midPos (sn 0) (B i) ((sn 0).pos i) 5 = b → i = i₀)
    (hm : m ≠ ld ∧ (B m).role = .free ∧ (B m).lab = l ∧
      ∀ i, i ≠ ld → (B i).role = .free → (B i).lab = l → (B m).id ≤ (B i).id) :
    Slot8 (sn 0) (sn 8) l ld b (fun i => endReg (hitReg l N B i₀ (some m) i)) (T₀ + 8) Y := by
  have h1 := hsn.lo
  have h2 := hsn.hi
  have h3 := hsn.div
  have hids5 : ∀ r ≤ 8, ∀ i, ((sn r).reg i).id = ((sn 0).reg i).id := by
    intro r
    induction r with
    | zero => intro _ _; rfl
    | succ r ih =>
      intro hr i
      exact (round_good (hsn.round r (by omega)) (hsn.goods r (by omega)) (by omega) (by omega) i).2.1.trans
        (ih (by omega) i)
  have hC' := hit_cast (N := N) (m := some m) hC hi1 hi2 hi3 hi4
  have hmid : Mid (sn 0) (sn 6) l (· = ld) (hitReg l N B i₀ (some m)) (sn 0).pos (T₀ + 5 + 1) 6 :=
    mid_hit (b := b) (hsn.round 5 (by omega)) (hsn.graph 5 (by omega)) (hsn.goods 5 (by omega)) (by omega)
      (by omega) (by omega) h5.mid hC (by rw [h5.reg]; exact h5.lab) (by rw [h5.reg]; exact hc) h5.pos
      (Or.inl (by unfold Snap.role; rw [h5.reg]; exact (hw 5 (by omega)).1)) hi1 hi2 hi3 hi4 hi5 huniq
      (fun i g1 g2 g3 => ⟨hf2 i g1 g2 g3, by simp⟩)
      (fun i j h => hids i j (by rw [← hids5 5 (by omega) i, ← hids5 5 (by omega) j]; exact h))
      (fun m₀ h => by cases h; exact hm)
  have h6 : St (sn 0) (sn 6) l ld (hitReg l N B i₀ (some m)) (sn 0).pos b (T₀ + 6) 6 Y := by
    obtain ⟨co, hco, hreg, hpos⟩ := (hsn.round 5 (by omega)).step ld
    have hw5 := hw 5 (by omega)
    have hl : ((sn 5).reg ld).role = .lead := by rw [h5.reg]; exact hw5.1
    unfold outOf at hreg hpos
    rw [core_lead (T := T₀ + 5) (N := N) ((hsn.goods 5 (by omega) ld).lead hl) (by omega) (by omega),
      show (T₀ + 5) % 8 = 5 by omega, h5.reg,
      leader_wait (Y := { Y with T := T₀ + 5 }) (T := T₀ + 5) hN rfl (by omega) (fun _ => by omega)
        (by omega) hw5 (Or.inr (rd_got (Or.inl hgot)))] at hreg hpos
    exact ⟨hmid, hreg, hpos.trans h5.pos, h5.lab⟩
  refine slot_tail (r := 6) hsn hC' (hit_ways hW) ?_ hN (Or.inl hgot) hw (Or.inr ⟨hc, le_rfl⟩) (by omega) 1
    (by omega) h6
  intro i g1 g2 g3
  unfold hitReg at g2 g3
  by_cases g4 : i = i₀
  · simp only [g4, ite_true] at g2
    rw [show ({ B i₀ with trip := 3 } : Reg).role = (B i₀).role from rfl, hi2] at g2; cases g2
  · simp only [g4, ite_false] at g2 g3
    by_cases g5 : some i = some m
    · simp only [g5, ite_true] at g2; cases g2
    · simp only [g5, ite_false] at g2 g3
      exact hf2 i g1 g2 g3

/-- **UNCOVER at the last second home, without an unsettled robot**: the leader settles there. -/
theorem slot_settle {i₀ : Fin k} {x : ℕ} {R : NodeRec} (hsn : SlotRun sn N T₀)
    (hC : Cast N l (· = ld) B)
    (hW : Ways (sn 0) l ld B (sn 0).pos)
    (hf : ∀ i, i ≠ ld → (B i).role = .free → (B i).lab ≠ l)
    (hids : ∀ i j, ((sn 0).reg i).id = ((sn 0).reg j).id → i = j)
    (h5 : St (sn 0) (sn 5) l ld B (sn 0).pos b (T₀ + 5) 5 { stlReg x l N 0 R with cmd := .unpair })
    (hi1 : i₀ ≠ ld) (hi2 : (B i₀).role = .stl) (hi3 : (B i₀).lab = l) (hi4 : (B i₀).two = true)
    (hi5 : midPos (sn 0) (B i₀) ((sn 0).pos i₀) 5 = b)
    (huniq : ∀ i, i ≠ ld → (B i).role = .stl → (B i).lab = l → (B i).two = true →
      midPos (sn 0) (B i) ((sn 0).pos i) 5 = b → i = i₀) :
    (∀ i, i ≠ ld → (B i).role = .stl → (B i).lab = l →
      (sn 8).reg i = { endReg (hitReg l N B i₀ none i) with T := T₀ + 8 } ∧
        (sn 8).pos i = (sn 0).pos i) ∧
    (∀ i, i ≠ ld → (sn 8).role i ≠ .neu → ((sn 8).reg i).lab = l →
      (B i).lab = l ∧ (B i).role = .stl) ∧
    (sn 8).reg ld = stlReg x l N (T₀ + 8) R ∧ (sn 8).pos ld = b := by
  have h1 := hsn.lo
  have h2 := hsn.hi
  have h3 := hsn.div
  have hids5 : ∀ r ≤ 8, ∀ i, ((sn r).reg i).id = ((sn 0).reg i).id := by
    intro r
    induction r with
    | zero => intro _ _; rfl
    | succ r ih =>
      intro hr i
      exact (round_good (hsn.round r (by omega)) (hsn.goods r (by omega)) (by omega) (by omega) i).2.1.trans
        (ih (by omega) i)
  have hC' := hit_cast (N := N) (m := none) hC hi1 hi2 hi3 hi4
  have hW' := hit_ways (N := N) (i₀ := i₀) (m := none) hW
  have hrl : ∀ i, (hitReg l N B i₀ none i).role = (B i).role ∧
      (hitReg l N B i₀ none i).lab = (B i).lab := by
    intro i; unfold hitReg; split
    · exact ⟨rfl, rfl⟩
    · simp
  have m6 : Mid (sn 0) (sn 6) l (· = ld) (hitReg l N B i₀ none) (sn 0).pos (T₀ + 5 + 1) 6 :=
    mid_hit (b := b) (hsn.round 5 (by omega)) (hsn.graph 5 (by omega)) (hsn.goods 5 (by omega)) (by omega)
      (by omega) (by omega) h5.mid hC (by rw [h5.reg]; rfl) (by rw [h5.reg]) h5.pos
      (Or.inr ⟨by unfold Snap.role; rw [h5.reg]; rfl, rfl, by rw [h5.reg]; rfl, by rw [h5.reg]; rfl⟩)
      hi1 hi2 hi3 hi4 hi5 huniq (fun i g1 g2 g3 => absurd g3 (hf i g1 g2))
      (fun i j h => hids i j (by rw [← hids5 5 (by omega) i, ← hids5 5 (by omega) j]; exact h))
      (fun m₀ h => by cases h)
  -- the former leader as a settled robot
  have own : ∀ r, r < 8 → ∀ c : Cmd, (c = .no ∨ (c = .unpair ∧ r = 5)) →
      Mid (sn 0) (sn r) l (· = ld) (if r = 5 then B else hitReg l N B i₀ none) (sn 0).pos (T₀ + r) r →
      5 ≤ r → (sn r).reg ld = { stlReg x l N (T₀ + r) R with cmd := c } → (sn r).pos ld = b →
      (sn (r + 1)).reg ld = stlReg x l N (T₀ + r + 1) R ∧ (sn (r + 1)).pos ld = b := by
    intro r hr c hc hM h5r hreg0 hpos0
    obtain ⟨co, hco, hreg, hpos⟩ := (hsn.round r (by omega)).step ld
    have hg := hsn.goods r (by omega)
    have hs : ((sn r).reg ld).role = .stl := by rw [hreg0]; rfl
    have hCr : Cast N l (· = ld) (if r = 5 then B else hitReg l N B i₀ none) := by
      split
      · exact hC
      · exact hC'
    have hfr : ∀ j, j ≠ ld → (sn r).role j = .free → ((sn r).reg j).lab ≠ l := by
      intro j hj g1 g2
      obtain ⟨g3, g4⟩ := hM.of_free j hj g1 g2
      split at g3
      · rw [ite_eq_left (by assumption)] at g4; exact hf j hj g3 g4
      · rename_i g5
        rw [ite_eq_right g5] at g4
        rw [(hrl j).1] at g3; rw [(hrl j).2] at g4; exact hf j hj g3 g4
    have hq : QuietS ({ stlReg x l N (T₀ + r) R with cmd := c } : Reg).lab r false co := by
      intro b' hb'
      obtain ⟨j, hj, -, rfl⟩ := hco.mem.1 hb'
      refine ⟨(good_cmd (hg j)).2, fun g1 g2 => ?_, fun g1 g2 => ?_⟩
      · rcases hM.quiet hCr j hj (by unfold Snap.role; rcases g2 with g2 | g2 <;> rw [g2] <;> decide) g1
          with g | g
        · exact Or.inl g
        · exact absurd g1 (hfr j hj g)
      · obtain ⟨g3, g4⟩ := hM.of_stl j hj g2 g1
        rw [(hM.stl j hj g3 g4).1]
        exact (hCr.stl j hj g3 g4).trip_ne
    unfold outOf at hreg hpos
    rw [core_stl (T := T₀ + r) (N := N) ((hg ld).stl hs) (hco.good hg) (by omega) (by omega),
      show (T₀ + r) % 8 = r by omega, hreg0,
      settler_one (T := T₀ + r) (N := N) rfl rfl (by omega) rfl rfl rfl hq] at hreg hpos
    refine ⟨?_, hpos.trans hpos0⟩
    rw [hreg]
    rcases hc with hc | ⟨hc, -⟩
    · subst hc; rfl
    · subst hc
      rw [ite_eq_left (by simp [h5r])]
      rfl
  have l6 := own 5 (by omega) .unpair (Or.inr ⟨rfl, rfl⟩) h5.mid le_rfl h5.reg h5.pos
  have still : ∀ r, (sn r).reg ld = stlReg x l N (T₀ + r) R → Still (sn r) l (· = ld) r := by
    intro r hr i hi _ _
    subst hi
    rw [hr]
    exact ⟨Or.inl rfl, fun _ => ⟨by simp [stlReg], by simp [stlReg]⟩⟩
  have m7 : Mid (sn 0) (sn 7) l (· = ld) (hitReg l N B i₀ none) (sn 0).pos (T₀ + 6 + 1) 7 :=
    mid_step (r := 6) (hsn.round 6 (by omega)) (hsn.graph 6 (by omega)) (hsn.goods 6 (by omega))
      (by omega) (by omega) (by omega) (by omega) m6 hC' (still 6 l6.1)
  have l7 := own 6 (by omega) .no (Or.inl rfl) m6 (by omega) l6.1 l6.2
  have l8 := own 7 (by omega) .no (Or.inl rfl) m7 (by omega) l7.1 l7.2
  refine ⟨fun i g1 g2 g3 => ?_, fun i g1 g2 g3 => ?_, l8.1, l8.2⟩
  · have g2' := (hrl i).1.trans g2
    have g3' := (hrl i).2.trans g3
    obtain ⟨g4, g5⟩ := mid_stl (r := 7) (hsn.round 7 (by omega)) (hsn.graph 7 (by omega))
      (hsn.goods 7 (by omega)) (by omega) (by omega) (by omega) m7 hC' (still 7 l7.1) i g1 g2' g3'
    rw [ite_eq_left rfl] at g4
    exact ⟨g4, g5.trans (hW'.home i g1 g2' g3')⟩
  · obtain ⟨g4, g5⟩ := mid_back (hsn.round 7 (by omega)) (hsn.goods 7 (by omega)) (by omega) (by omega) m7
      (fun j hj g _ => by subst hj; unfold Snap.role at g; rw [l7.1] at g; cases g) i g1 g2 g3
    rw [(hrl i).1] at g5; rw [(hrl i).2] at g4
    refine ⟨g4, ?_⟩
    rcases g5 with g5 | g5
    · exact g5
    · exact absurd g4 (hf i g1 g5)
end


/-! ## Renaming the sites of a tree -/

/-- Rename the sites of a child list. -/
def kmap {α β : Type} (σ : α → β) : Kids α → Kids β
  | .nil => .nil
  | .node x a b => .node (σ x) (kmap σ a) (kmap σ b)

/-- Rename the sites of an entry of a tour. -/
def vmap {α β : Type} (σ : α → β) (v : Visit α) : Visit β := ⟨σ v.site, v.dep, v.came.map σ⟩

section Kids
variable {α β : Type} (σ : α → β)

theorem sites_kmap (F : Kids α) : (kmap σ F).sites = F.sites.map σ := by
  induction F with
  | nil => rfl
  | node x a b iha ihb => simp [kmap, Kids.sites, iha, ihb]

theorem walk_kmap (F : Kids α) : ∀ y d, (kmap σ F).walk (σ y) d = (F.walk y d).map (vmap σ) := by
  induction F with
  | nil => intro y d; rfl
  | node x a b iha ihb => intro y d; simp [kmap, Kids.walk, iha, ihb, vmap]

theorem tour_kmap (F : Kids α) : (kmap σ F).tour = F.tour.map (vmap σ) := by
  cases F with
  | nil => rfl
  | node x a b => simp [kmap, Kids.tour, walk_kmap, vmap]

/-- An entry of a walk is at the start or at a site of the list. -/
theorem walk_site (F : Kids α) : ∀ y d, ∀ v ∈ F.walk y d,
    (v.site = y ∨ v.site ∈ F.sites) ∧ (∀ c, v.came = some c → c ∈ F.sites) := by
  induction F with
  | nil => intro y d v hv; cases hv
  | node x a b iha ihb =>
    intro y d v hv
    simp only [Kids.walk, List.mem_cons, List.mem_append] at hv
    simp only [Kids.sites, List.mem_cons, List.mem_append]
    rcases hv with rfl | hv | rfl | hv
    · exact ⟨Or.inr (Or.inl rfl), fun c h => by cases h⟩
    · obtain ⟨h1, h2⟩ := iha x (d + 1) v hv
      exact ⟨Or.inr (h1.imp id Or.inl), fun c h => Or.inr (Or.inl (h2 c h))⟩
    · exact ⟨Or.inl rfl, fun c h => by cases h; exact Or.inl rfl⟩
    · obtain ⟨h1, h2⟩ := ihb y d v hv
      exact ⟨h1.imp id fun h => Or.inr (Or.inr h), fun c h => Or.inr (Or.inr (h2 c h))⟩

/-- The walk enters every site. -/
theorem walk_all (F : Kids α) : ∀ y d, ∀ x ∈ F.sites, ∃ v ∈ F.walk y d, v.site = x := by
  induction F with
  | nil => intro y d x hx; cases hx
  | node x a b iha ihb =>
    intro y d z hz
    simp only [Kids.sites, List.mem_cons, List.mem_append] at hz
    simp only [Kids.walk, List.mem_cons, List.mem_append]
    rcases hz with rfl | hz | hz
    · exact ⟨_, Or.inl rfl, rfl⟩
    · obtain ⟨v, h1, h2⟩ := iha x (d + 1) z hz; exact ⟨v, Or.inr (Or.inl h1), h2⟩
    · obtain ⟨v, h1, h2⟩ := ihb y d z hz; exact ⟨v, Or.inr (Or.inr (Or.inr h1)), h2⟩

/-- In a walk only the start has its depth. -/
theorem walk_dep (F : Kids α) : ∀ y d, ∀ v ∈ F.walk y d, d ≤ v.dep ∧ (v.dep = d → v.site = y) := by
  induction F with
  | nil => intro y d v hv; cases hv
  | node x a b iha ihb =>
    intro y d v hv
    simp only [Kids.walk, List.mem_cons, List.mem_append] at hv
    rcases hv with rfl | hv | rfl | hv
    · exact ⟨by simp, fun h => by simp at h⟩
    · have := iha x (d + 1) v hv; exact ⟨by omega, fun h => by omega⟩
    · exact ⟨le_rfl, fun _ => rfl⟩
    · exact ihb y d v hv
end Kids

section
variable {S S' : Snap n D k}

theorem rep_kmap (hG : S'.G = S.G) (σ : Site k → Site k) (F : Kids (Site k)) :
    ∀ y o, (∀ x, x = y ∨ x ∈ F.sites → siteRec S' (σ x) = siteRec S x ∧
      sitePos S' (σ x) = sitePos S x) → Rep S none y o F → Rep S' none (σ y) o (kmap σ F) := by
  induction F with
  | nil => intro y o _ h; exact h
  | node x a b iha ihb =>
    intro y o hσ h
    obtain ⟨p, v, u, h1, h2, h3, h4, h5, h6, h7⟩ := h
    obtain ⟨gy1, gy2⟩ := hσ y (Or.inl rfl)
    obtain ⟨gx1, gx2⟩ := hσ x (Or.inr (by simp [Kids.sites]))
    refine ⟨p, v, u, h1, gy2.trans h2, (hop_congr hG v p).trans h3, gx2.trans h4, ?_, ?_, ?_⟩
    · rw [gx1, hG]; exact h5
    · refine Eq.mp ?_ (iha x _ (fun z hz => hσ z (Or.inr ?_)) h6)
      · unfold kidOf; dsimp only; rw [gx1]
      · rcases hz with rfl | hz
        · simp [Kids.sites]
        · simp [Kids.sites, hz]
    · rw [gx1]
      refine ihb y _ (fun z hz => hσ z ?_) h7
      rcases hz with rfl | hz
      · exact Or.inl rfl
      · exact Or.inr (by simp [Kids.sites, hz])

/-- **The sites of the tree `l` in `S` and `S'` correspond by `σ`**, with the same nodes and records. -/
structure Moved (S S' : Snap n D k) (l : ℕ) (σ : Site k → Site k) : Prop where
  own : ∀ x, OwnSite S l x → OwnSite S' l (σ x) ∧ siteRec S' (σ x) = siteRec S x ∧
    sitePos S' (σ x) = sitePos S x
  onto : ∀ y, OwnSite S' l y → ∃ x, OwnSite S l x ∧ σ x = y
  inj : ∀ x y, OwnSite S l x → OwnSite S l y → σ x = σ y → x = y

theorem Moved.own_iff {l : ℕ} {σ : Site k → Site k} (h : Moved S S' l σ) (v : Fin n) :
    Own S' l v ↔ Own S l v := by
  constructor
  · rintro ⟨y, h1, h2⟩
    obtain ⟨x, h3, rfl⟩ := h.onto y h1
    exact ⟨x, h3, (h.own x h3).2.2.symm.trans h2⟩
  · rintro ⟨x, h1, h2⟩
    exact ⟨σ x, (h.own x h1).1, (h.own x h1).2.2.trans h2⟩

/-- **A tree goes over to the next snapshot** along a correspondence of its sites, if the nodes of other
trees stay nodes of other trees. -/
theorem treeInv_moved {l : ℕ} {σ : Site k → Site k} {door : Prop} {r : Site k} {τ : Kids (Site k)}
    (hG : S'.G = S.G) (h : Moved S S' l σ) (hF : door → ∀ u, Foreign S l u → Foreign S' l u)
    (hT : TreeInv S l none door r τ) : TreeInv S' l none door (σ r) (kmap σ τ) := by
  obtain ⟨a, ha, hrep⟩ := hT.shape
  have hr : OwnSite S l r := (hT.all r).1 (by rw [ha]; simp [Kids.sites])
  obtain ⟨-, hr2, -⟩ := h.own r hr
  refine ⟨⟨kmap σ a, by rw [ha]; rfl, ?_⟩, by rw [hr2]; exact hT.rootRec, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Eq.mp ?_ (rep_kmap hG σ a r _ (fun x hx => (h.own x ?_).2) hrep)
    · unfold kidOf; dsimp only; rw [hr2]
    · rcases hx with rfl | hx
      · exact hr
      · exact (hT.all x).1 (by rw [ha]; simp [Kids.sites, hx])
  · intro y hy h1
    obtain ⟨x, hx, rfl⟩ := h.onto y hy
    rw [(h.own x hx).2.1] at h1
    rw [hT.oneRoot x hx h1]
  · intro y
    rw [sites_kmap, List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (h.own x ((hT.all x).1 hx)).1
    · intro hy
      obtain ⟨x, hx, h1⟩ := h.onto y hy
      exact ⟨x, (hT.all x).2 hx, h1⟩
  · rw [sites_kmap]
    exact List.Nodup.map_on (fun x hx y hy hxy =>
      h.inj x y ((hT.all x).1 hx) ((hT.all y).1 hy) hxy) hT.nodup
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := h.onto y hy
    rw [(h.own x hx).2.1]; exact hT.plain x hx
  · intro hd
    obtain ⟨x, v, p, u, h1, h2, h3, h4, h5, h6⟩ := hT.doors hd
    refine ⟨σ x, v, p, u, (h.own x h1).1, (h.own x h1).2.2.trans h2, ?_, (hop_congr hG v p).trans h4,
      hF hd u h5, ?_⟩
    · rw [(h.own x h1).2.1]; exact h3
    · intro y hy h7
      obtain ⟨z, hz, rfl⟩ := h.onto y hy
      rw [(h.own z hz).2.1] at h7
      rw [h6 z hz h7]
  · intro hd y hy
    obtain ⟨x, hx, rfl⟩ := h.onto y hy
    rw [(h.own x hx).2.1]; exact hT.noDoors hd x hx

/-! ## The steps of a tour -/

/-- The parent pointer of the site `x` leads to the site `y`. -/
def ParentOf (S : Snap n D k) (x y : Site k) : Prop :=
  ∃ p u v, (siteRec S x).par = some p ∧ sitePos S x = some u ∧ sitePos S y = some v ∧ S.hop u p = some v

theorem hop_rev {S : Snap n D k} {v u : Fin n} {p : ℕ} (h : S.hop v p = some u) :
    S.hop u (revN (S.G.rev v) p) = some v := by
  unfold Snap.hop at h
  split at h
  · rename_i hp
    split at h
    · rename_i hd
      cases h
      have h1 := S.G.rev_valid v ⟨p, hp⟩ hd
      have h2 := S.G.rev_spec v ⟨p, hp⟩ hd
      unfold Snap.hop revN
      simp only [hp, dite_true, (S.G.rev v ⟨p, hp⟩).2, h1, ite_true, Fin.eta, h2]
    · cases h
  · cases h

/-- From the entry `v` the tour goes to the entry `w`: down by the next port, or up to the parent. -/
def NextV (S : Snap n D k) (v w : Visit (Site k)) : Prop :=
  (∃ p x u, nxt S v = some p ∧ w.came = none ∧ w.dep = v.dep + 1 ∧ sitePos S v.site = some x ∧
    S.hop x p = some u ∧ sitePos S w.site = some u) ∨
  (nxt S v = none ∧ v.dep = w.dep + 1 ∧ w.came = some v.site ∧ ParentOf S v.site w.site)

/-- `l` continues the tour from `v`. -/
def Steps (S : Snap n D k) : Visit (Site k) → List (Visit (Site k)) → Prop
  | _, [] => True
  | v, w :: l => NextV S v w ∧ Steps S w l

/-- The last entry. -/
def lastV : Visit (Site k) → List (Visit (Site k)) → Visit (Site k)
  | v, [] => v
  | _, w :: l => lastV w l

theorem Steps.append {l m : List (Visit (Site k))} {w : Visit (Site k)} :
    ∀ {v}, Steps S v l → NextV S (lastV v l) w → Steps S w m → Steps S v (l ++ w :: m) := by
  induction l with
  | nil => intro v _ h2 h3; exact ⟨h2, h3⟩
  | cons x l ih => intro v h1 h2 h3; exact ⟨h1.1, ih h1.2 h2 h3⟩

theorem lastV_append {l m : List (Visit (Site k))} {w : Visit (Site k)} :
    ∀ {v}, lastV v (l ++ w :: m) = lastV w m := by
  induction l with
  | nil => intro v; rfl
  | cons x l ih => intro v; exact ih

/-- A walk is a sequence of steps and ends where it began, with no next port. -/
theorem walk_steps (F : Kids (Site k)) : ∀ (v : Visit (Site k)), Rep S none v.site (nxt S v) F →
    Steps S v (F.walk v.site v.dep) ∧ (lastV v (F.walk v.site v.dep)).site = v.site ∧
      (lastV v (F.walk v.site v.dep)).dep = v.dep ∧ nxt S (lastV v (F.walk v.site v.dep)) = none := by
  induction F with
  | nil => intro v h; exact ⟨trivial, rfl, rfl, h⟩
  | node x a b iha ihb =>
    intro v h
    obtain ⟨p, y, u, h1, h2, h3, h4, h5, h6, h7⟩ := h
    obtain ⟨a1, a2, a3, a4⟩ := iha ⟨x, v.dep + 1, none⟩ h6
    obtain ⟨b1, b2, b3, b4⟩ := ihb ⟨v.site, v.dep, some x⟩ h7
    dsimp only at a1 a2 a3 a4 b1 b2 b3 b4
    have n1 : NextV S v ⟨x, v.dep + 1, none⟩ := Or.inl ⟨p, y, u, h1, rfl, rfl, h2, h3, h4⟩
    have n2 : NextV S (lastV ⟨x, v.dep + 1, none⟩ (a.walk x (v.dep + 1))) ⟨v.site, v.dep, some x⟩ := by
      refine Or.inr ⟨a4, a3, by rw [a2], ?_⟩
      rw [a2]
      exact ⟨_, u, y, h5, h4, h2, hop_rev h3⟩
    simp only [Kids.walk]
    refine ⟨⟨n1, a1.append n2 b1⟩, ?_⟩
    simp only [lastV, lastV_append]
    exact ⟨b2, b3, b4⟩

/-- Every entry of a walk below its start has its parent in the walk. -/
theorem walk_parent (F : Kids (Site k)) : ∀ y o d, Rep S none y o F → ∀ v ∈ F.walk y d,
    (v.site = y ∧ v.dep = d) ∨ ∃ w : Visit (Site k), ((w.site = y ∧ w.dep = d) ∨ w ∈ F.walk y d) ∧
      v.dep = w.dep + 1 ∧ ParentOf S v.site w.site := by
  induction F with
  | nil => intro y o d _ v hv; cases hv
  | node x a b iha ihb =>
    intro y o d h v hv
    obtain ⟨p, z, u, h1, h2, h3, h4, h5, h6, h7⟩ := h
    have hx : ParentOf S x y := ⟨_, u, z, h5, h4, h2, hop_rev h3⟩
    simp only [Kids.walk, List.mem_cons, List.mem_append] at hv ⊢
    rcases hv with rfl | hv | rfl | hv
    · exact Or.inr ⟨⟨y, d, none⟩, Or.inl ⟨rfl, rfl⟩, rfl, hx⟩
    · right
      rcases iha x _ (d + 1) h6 v hv with ⟨g1, g2⟩ | ⟨w, g1 | g1, g2, g3⟩
      · exact ⟨⟨y, d, none⟩, Or.inl ⟨rfl, rfl⟩, g2, by rw [g1]; exact hx⟩
      · exact ⟨⟨x, d + 1, none⟩, Or.inr (Or.inl rfl), by rw [g2, g1.2], by rw [← g1.1]; exact g3⟩
      · exact ⟨w, Or.inr (Or.inr (Or.inl g1)), g2, g3⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · rcases ihb y _ d h7 v hv with g | ⟨w, g1 | g1, g2, g3⟩
      · exact Or.inl g
      · exact Or.inr ⟨w, Or.inl g1, g2, g3⟩
      · exact Or.inr ⟨w, Or.inr (Or.inr (Or.inr (Or.inr g1))), g2, g3⟩

section Tour
variable {l : ℕ} {door : Prop} {r : Site k} {τ : Kids (Site k)}

theorem tour_steps (hT : TreeInv S l none door r τ) :
    ∃ a, τ.tour = ⟨r, 0, none⟩ :: Kids.walk r 0 a ∧ Steps S ⟨r, 0, none⟩ (Kids.walk r 0 a) ∧
      (lastV ⟨r, 0, none⟩ (Kids.walk r 0 a)).dep = 0 ∧
      nxt S (lastV ⟨r, 0, none⟩ (Kids.walk r 0 a)) = none := by
  obtain ⟨a, ha, hrep⟩ := hT.shape
  obtain ⟨h1, h2, h3, h4⟩ := walk_steps (S := S) a ⟨r, 0, none⟩ hrep
  exact ⟨a, by rw [ha]; rfl, h1, h3, h4⟩

theorem steps_mid {pre post : List (Visit (Site k))} {v : Visit (Site k)} :
    ∀ {u m}, u :: m = pre ++ v :: post → Steps S u m → Steps S v post ∧ lastV u m = lastV v post := by
  induction pre with
  | nil => intro u m h h1; cases h; exact ⟨h1, rfl⟩
  | cons x pre ih =>
    intro u m h h1
    rw [List.cons_append] at h
    injection h with h2 h3
    cases m with
    | nil => simp at h3
    | cons y m => exact ih (u := y) (m := m) h3 h1.2

/-- **One step of a tour**: at the end of the tour there is no next port and the depth is 0; otherwise
the next entry is reached by the next port, or by the parent pointer. -/
theorem tour_next (hT : TreeInv S l none door r τ) {pre post : List (Visit (Site k))}
    {v : Visit (Site k)} (h : τ.tour = pre ++ v :: post) :
    (post = [] ∧ nxt S v = none ∧ v.dep = 0) ∨ ∃ w post', post = w :: post' ∧ NextV S v w := by
  obtain ⟨a, h1, h2, h3, h4⟩ := tour_steps hT
  obtain ⟨h5, h6⟩ := steps_mid (h1.symm.trans h) h2
  cases post with
  | nil => left; rw [h6] at h3 h4; exact ⟨rfl, h4, h3⟩
  | cons w post' => exact Or.inr ⟨w, post', rfl, h5.1⟩

theorem tour_own (hT : TreeInv S l none door r τ) {v : Visit (Site k)} (h : v ∈ τ.tour) :
    OwnSite S l v.site ∧ ∀ c, v.came = some c → OwnSite S l c := by
  obtain ⟨a, ha, -⟩ := hT.shape
  have hs : ∀ x, x = r ∨ x ∈ a.sites → OwnSite S l x := by
    intro x hx; refine (hT.all x).1 ?_; rw [ha]; simpa [Kids.sites] using hx
  rw [ha] at h
  simp only [Kids.tour, List.mem_cons] at h
  rcases h with rfl | h
  · exact ⟨hs _ (Or.inl rfl), fun c h => by cases h⟩
  · obtain ⟨h1, h2⟩ := walk_site a r 0 v h
    exact ⟨hs _ h1, fun c hc => hs _ (Or.inr (h2 c hc))⟩

theorem tour_root (hT : TreeInv S l none door r τ) {v : Visit (Site k)} (h : v ∈ τ.tour)
    (hd : v.dep = 0) : v.site = r := by
  obtain ⟨a, ha, -⟩ := hT.shape
  rw [ha] at h
  simp only [Kids.tour, List.mem_cons] at h
  rcases h with rfl | h
  · rfl
  · exact (walk_dep a r 0 v h).2 hd

theorem tour_all (hT : TreeInv S l none door r τ) {x : Site k} (h : OwnSite S l x) :
    ∃ v ∈ τ.tour, v.site = x := by
  obtain ⟨a, ha, -⟩ := hT.shape
  have h1 := (hT.all x).2 h
  rw [ha] at h1 ⊢
  simp only [Kids.sites, List.append_nil, List.mem_cons] at h1
  simp only [Kids.tour, List.mem_cons]
  rcases h1 with rfl | h1
  · exact ⟨_, Or.inl rfl, rfl⟩
  · obtain ⟨v, h2, h3⟩ := walk_all a r 0 x h1; exact ⟨v, Or.inr h2, h3⟩

theorem tour_parent (hT : TreeInv S l none door r τ) {v : Visit (Site k)} (h : v ∈ τ.tour)
    (hd : v.dep ≠ 0) : ∃ w ∈ τ.tour, v.dep = w.dep + 1 ∧ ParentOf S v.site w.site := by
  obtain ⟨a, ha, hrep⟩ := hT.shape
  rw [ha] at h ⊢
  simp only [Kids.tour, List.mem_cons] at h ⊢
  rcases h with rfl | h
  · exact absurd rfl hd
  · rcases walk_parent a r _ 0 hrep v h with h1 | ⟨w, h1 | h1, h2, h3⟩
    · exact absurd h1.2 hd
    · exact ⟨⟨r, 0, none⟩, Or.inl rfl, by rw [h2, h1.2], by rw [← h1.1]; exact h3⟩
    · exact ⟨w, Or.inr h1, h2, h3⟩
end Tour

theorem nxt_vmap {l : ℕ} {σ : Site k → Site k} (h : Moved S S' l σ) {v : Visit (Site k)}
    (h1 : OwnSite S l v.site) (h2 : ∀ c, v.came = some c → OwnSite S l c) :
    nxt S' (vmap σ v) = nxt S v := by
  unfold nxt vmap
  cases hc : v.came with
  | none => dsimp only [Option.map]; rw [(h.own _ h1).2.1]
  | some c => dsimp only [Option.map]; rw [(h.own _ (h2 c hc)).2.1]
end


/-! ## The sites after a slot -/

section
variable {S S' : Snap n D k} {l : ℕ}

theorem site_same (hG : S'.G = S.G) {i : Fin k} {T : ℕ} (h : S'.reg i = { S.reg i with T := T })
    (hp : S'.pos i = S.pos i) (c : Bool) :
    (OwnSite S' l (i, c) ↔ OwnSite S l (i, c)) ∧ siteRec S' (i, c) = siteRec S (i, c) ∧
      sitePos S' (i, c) = sitePos S (i, c) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold OwnSite IsSite Snap.role; rw [h]
  · unfold siteRec; rw [h]
  · unfold sitePos; dsimp only; rw [h, hp]
    cases c
    · rfl
    · exact pathEnd_congr hG _ _

/-- The settled robots of the tree have not changed. -/
theorem moved_id (hG : S'.G = S.G)
    (h : ∀ i, (S.role i = .stl ∧ (S.reg i).lab = l) ∨ (S'.role i = .stl ∧ (S'.reg i).lab = l) →
      ∃ T, S'.reg i = { S.reg i with T := T } ∧ S'.pos i = S.pos i) : Moved S S' l id := by
  refine ⟨?_, ?_, fun x y _ _ h => h⟩
  · rintro ⟨i, c⟩ hx
    obtain ⟨T, h1, h2⟩ := h i (Or.inl ⟨hx.1.1, hx.2⟩)
    obtain ⟨h3, h4, h5⟩ := site_same (l := l) hG h1 h2 c
    exact ⟨h3.2 hx, h4, h5⟩
  · rintro ⟨i, c⟩ hx
    obtain ⟨T, h1, h2⟩ := h i (Or.inr ⟨hx.1.1, hx.2⟩)
    exact ⟨(i, c), (site_same (l := l) hG h1 h2 c).1.1 hx, rfl⟩

/-- The second home of `i₀` becomes the first home of `m`. -/
def swap (i₀ m : Fin k) (x : Site k) : Site k := if x = (i₀, true) then (m, false) else x

theorem moved_swap (hG : S'.G = S.G) {i₀ m : Fin k} {b : Fin n} {T T' N y : ℕ}
    (hi : S.role i₀ = .stl) (hil : (S.reg i₀).lab = l) (hi2 : (S.reg i₀).two = true)
    (hib : sitePos S (i₀, true) = some b) (hm : S.role m ≠ .stl)
    (h0 : S'.reg i₀ = { single (S.reg i₀) with T := T }) (h0p : S'.pos i₀ = S.pos i₀)
    (h1 : S'.reg m = stlReg y l N T' (S.reg i₀).rec1) (h1p : S'.pos m = b)
    (h : ∀ i, i ≠ i₀ → i ≠ m →
      (S.role i = .stl ∧ (S.reg i).lab = l) ∨ (S'.role i = .stl ∧ (S'.reg i).lab = l) →
      ∃ T, S'.reg i = { S.reg i with T := T } ∧ S'.pos i = S.pos i) :
    Moved S S' l (swap i₀ m) := by
  have him : i₀ ≠ m := fun h => hm (h ▸ hi)
  have hnew : OwnSite S' l (m, false) := by
    refine ⟨⟨?_, fun h => by cases h⟩, ?_⟩
    · unfold Snap.role; rw [h1]; rfl
    · rw [h1]; rfl
  have hold : OwnSite S' l (i₀, false) := by
    refine ⟨⟨?_, fun h => by cases h⟩, ?_⟩
    · unfold Snap.role; rw [h0]; exact hi
    · rw [h0]; exact hil
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, c⟩ hx
    unfold swap
    by_cases h2 : ((i, c) : Site k) = (i₀, true)
    · rw [ite_eq_left h2, h2]
      refine ⟨hnew, ?_, ?_⟩
      · unfold siteRec; simp only [Bool.false_eq_true, ite_false, ite_true]; rw [h1]; rfl
      · rw [hib]; unfold sitePos; simp only [Bool.false_eq_true, ite_false]; rw [h1p]
    · rw [ite_eq_right h2]
      by_cases h3 : i = i₀
      · have hc : c = false := by
          cases c
          · rfl
          · exact absurd (by rw [h3]) h2
        subst h3; subst hc
        refine ⟨hold, ?_, ?_⟩
        · unfold siteRec; simp only [Bool.false_eq_true, ite_false]; rw [h0]; rfl
        · unfold sitePos; simp only [Bool.false_eq_true, ite_false]; rw [h0p]
      · have h4 : i ≠ m := fun h => hm (h ▸ hx.1.1)
        obtain ⟨T, h5, h6⟩ := h i h3 h4 (Or.inl ⟨hx.1.1, hx.2⟩)
        obtain ⟨h7, h8, h9⟩ := site_same (l := l) hG h5 h6 c
        exact ⟨h7.2 hx, h8, h9⟩
  · rintro ⟨i, c⟩ hx
    by_cases h3 : i = i₀
    · have hc : c = false := by
        cases c
        · rfl
        · have h4 := hx.1.2 rfl
          dsimp only at h4
          rw [h3, h0] at h4; cases h4
      subst h3; subst hc
      exact ⟨(i, false), ⟨⟨hi, fun h => by cases h⟩, hil⟩, by simp [swap]⟩
    · by_cases h4 : i = m
      · have hc : c = false := by
          cases c
          · rfl
          · have h5 := hx.1.2 rfl
            dsimp only at h5
            rw [h4, h1] at h5; cases h5
        subst h4; subst hc
        exact ⟨(i₀, true), ⟨⟨hi, fun _ => hi2⟩, hil⟩, by simp [swap]⟩
      · obtain ⟨T, h5, h6⟩ := h i h3 h4 (Or.inr ⟨hx.1.1, hx.2⟩)
        exact ⟨(i, c), (site_same (l := l) hG h5 h6 c).1.1 hx, by simp [swap, h3]⟩
  · intro x z hx hz hxz
    unfold swap at hxz
    split at hxz <;> split at hxz
    · rename_i g1 g2; rw [g1, g2]
    · exact absurd (by rw [← hxz] at hz; exact hz.1.1) hm
    · exact absurd (by rw [hxz] at hx; exact hx.1.1) hm
    · exact hxz

/-! ## The step of a tree -/

/-- **What a slot does to the tree `l`** if its leader `ld` begins at `b` and ends its rounds 0 to 6
with the register `Y`: the sites go over by `σ`, the leader and the unsettled robots make one move. -/
structure Res (S S' : Snap n D k) (l : ℕ) (ld : Fin k) (b : Fin n) (T : ℕ) (σ : Site k → Site k)
    (Y : Reg) : Prop where
  moved : Moved S S' l σ
  lead : S'.reg ld = { endLead Y with T := T } ∧ S'.pos ld = goTo S b Y.mv
  mates : ∀ i, i ≠ ld → S'.role i = .free → (S'.reg i).lab = l →
    S.role i = .free ∧ (S.reg i).lab = l ∧ S'.reg i = { S.reg i with T := T } ∧
      S'.pos i = goTo S b Y.mv
  same : ∀ i, (S'.role i ≠ .neu ∧ (S'.reg i).lab = l) ↔ (S.role i ≠ .neu ∧ (S.reg i).lab = l)
  home : ∀ i, S'.role i = .stl → (S'.reg i).lab = l → ((S'.reg i).here = 1 ∧ (S'.reg i).plen ≤ 3 ∧
    (S'.reg i).trip = if (S'.reg i).two then 2 else 0) ∧ ((S'.reg i).transit = false ∧
    (S'.reg i).mv = none ∧ (S'.reg i).cmd = .no ∧ (S'.reg i).got = false) ∧
    ((S'.reg i).two = true → S'.reg i = { S.reg i with T := T } ∧ S'.pos i = S.pos i)

/-- What the slot lemmas need about the tree `l` at a slot boundary. -/
structure TreeOk (S : Snap n D k) (N T l : ℕ) (ld : Fin k) (b : Fin n) : Prop where
  lead : S.role ld = .lead
  lab : (S.reg ld).lab = l
  pos : S.pos ld = b
  only : ∀ i, S.role i = .lead → (S.reg i).lab = l → i = ld
  rest : ∀ i, S.role i ≠ .neu → (S.reg i).N = N ∧ (S.reg i).T = T ∧ (S.reg i).transit = false ∧
    (S.reg i).walk = false ∧ (S.reg i).cmd = .no
  rest2 : ∀ i, S.role i ≠ .neu → (S.reg i).mv = none ∧ (S.reg i).got = false
  home : ∀ i, S.role i = .stl → (S.reg i).here = 1 ∧ (S.reg i).plen ≤ 3 ∧
    (S.reg i).trip = if (S.reg i).two then 2 else 0
  paths : ∀ i, IsSite S (i, true) →
    ∃ u, sitePos S (i, true) = some u ∧ pathEnd S u (backs (S.reg i)) = some (S.pos i)
  apart : ∀ x y v, IsSite S x → IsSite S y → sitePos S x = some v → sitePos S y = some v → x = y
  resting : Resting S ld b
  ids : ∀ i j, (S.reg i).id = (S.reg j).id → i = j

theorem withT {a : Reg} {T : ℕ} (h : a.T = T) : a = { a with T := T } := by subst h; rfl

section Ok
variable {N T : ℕ} {ld : Fin k} {b : Fin n}

theorem TreeOk.st (h : TreeOk S N T l ld b) : St S S l ld S.reg S.pos b T 0 (S.reg ld) := by
  refine ⟨⟨fun i _ h2 h3 => ⟨?_, ?_⟩, fun i _ h2 h3 => ⟨?_, rfl⟩, fun i h1 h2 h3 => ⟨h3, ?_⟩⟩,
    ?_, h.pos, h.lab⟩
  · have h4 := (h.rest i (by unfold Snap.role; rw [h2]; decide)).2.1
    have h5 := (h.home i h2).1
    unfold midReg hereAt
    generalize S.reg i = a at h4 h5
    cases a
    simp only at h4 h5
    subst h4; subst h5
    simp
  · unfold midPos; split <;> rfl
  · exact withT (h.rest i (by unfold Snap.role; rw [h2]; decide)).2.1
  · cases h4 : (S.reg i).role with
    | neu => exact absurd h4 h2
    | stl => exact Or.inl rfl
    | free => exact Or.inr rfl
    | lead => exact absurd (h.only i h4 h3) h1
  · exact withT (h.rest ld (by rw [h.lead]; decide)).2.1

theorem TreeOk.cast (h : TreeOk S N T l ld b) : Cast N l (· = ld) S.reg := by
  refine ⟨fun i _ h2 h3 => ?_, fun i _ h2 h3 => ?_⟩
  · obtain ⟨h4, h5, h6, h7, h8⟩ := h.rest i (by unfold Snap.role; rw [h2]; decide)
    obtain ⟨h9, h10, h11⟩ := h.home i h2
    refine ⟨h2, h7, h9, h8, ?_, fun h12 => ?_, h4⟩
    · split
      · rfl
      · rename_i h12; rw [h11, ite_eq_right h12]
    · left; rw [h11, ite_eq_left h12]
  · obtain ⟨h4, h5, h6, h7, h8⟩ := h.rest i (by unfold Snap.role; rw [h2]; decide)
    obtain ⟨-, h9, h10⟩ := h.resting i (by unfold Mate mate; simp [h2, h3, h.lab, h6])
    exact ⟨h6, h9, h10⟩

theorem TreeOk.free_pos (h : TreeOk S N T l ld b) (i : Fin k) (h2 : (S.reg i).role = .free)
    (h3 : (S.reg i).lab = l) : S.pos i = b := by
  have h6 := (h.rest i (by unfold Snap.role; rw [h2]; decide)).2.2.1
  exact (h.resting i (by unfold Mate mate; simp [h2, h3, h.lab, h6])).1

theorem TreeOk.ways (h : TreeOk S N T l ld b) : Ways S l ld S.reg S.pos := by
  intro i _ h2 _ h4
  obtain ⟨u, h5, h6⟩ := h.paths i ⟨h2, fun _ => h4⟩
  exact ⟨(h.home i h2).2.1, u, h5, h6⟩

/-- A coverer is at its second home in rounds 4 and 5. -/
theorem TreeOk.mid_pos (h : TreeOk S N T l ld b) (i : Fin k) (h2 : (S.reg i).role = .stl) (q : ℕ)
    (hq : q = 4 ∨ q = 5) :
    sitePos S (i, (S.reg i).two) = some (midPos S (S.reg i) (S.pos i) q) := by
  unfold midPos
  cases h4 : (S.reg i).two with
  | false => rfl
  | true =>
    obtain ⟨u, h5, h6⟩ := h.paths i ⟨h2, fun _ => h4⟩
    have h7 := tripPos_out (h.home i h2).2.1 h5
    rw [h5]
    simp only [ite_true]
    rcases hq with rfl | rfl
    · rw [h7.1]
    · rw [h7.2]

theorem endReg_plain {a : Reg} (h : a.trip = if a.two then 2 else 0) : endReg a = a := by
  unfold endReg
  rw [ite_eq_right]
  rintro ⟨-, h1, h2⟩
  rw [h, h1] at h2; cases h2

/-- The slot changes no settled robot. -/
theorem res_id {Y : Reg} (hG : S'.G = S.G) (h : TreeOk S N T l ld b) {T' : ℕ} (hr : Y.role = .lead)
    (hl : Y.lab = l) (h8 : Slot8 S S' l ld b (fun i => endReg (S.reg i)) T' Y) :
    Res S S' l ld b T' id Y := by
  have hld : S'.role ld = .lead := by unfold Snap.role; rw [h8.lead.1]; exact hr
  have hE : ∀ i, (S.reg i).role = .stl → endReg (S.reg i) = S.reg i := fun i hi =>
    endReg_plain (h.home i hi).2.2
  have hstl : ∀ i, (S.role i = .stl ∧ (S.reg i).lab = l) ∨ (S'.role i = .stl ∧ (S'.reg i).lab = l) →
      S'.reg i = { S.reg i with T := T' } ∧ S'.pos i = S.pos i ∧ S.role i = .stl := by
    rintro i (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have h3 : i ≠ ld := by intro h4; rw [h4, h.lead] at h1; cases h1
      obtain ⟨h4, h5⟩ := h8.stl i h3 ((endReg_role _).1.trans h1) ((endReg_role _).2.trans h2)
      (try dsimp only at h4)
      rw [hE i h1] at h4
      exact ⟨h4, h5, h1⟩
    · have h3 : i ≠ ld := by intro h4; rw [h4, hld] at h1; cases h1
      obtain ⟨h4, h5⟩ := h8.back i h3 (by rw [h1]; decide) h2
      have h6 := (endReg_role (S.reg i)).1
      rcases h5 with h5 | h5
      · obtain ⟨h7, h9⟩ := h8.stl i h3 h5 h4
        (try dsimp only at h7)
        rw [hE i (h6.symm.trans h5)] at h7
        exact ⟨h7, h9, h6.symm.trans h5⟩
      · exfalso
        have h7 := (h8.free i h3 h5 h4).1
        unfold Snap.role at h1
        rw [h7] at h1
        exact absurd (h5.symm.trans h1) (by decide)
  refine ⟨moved_id hG fun i hi => ⟨T', (hstl i hi).1, (hstl i hi).2.1⟩, h8.lead, ?_, ?_, ?_⟩
  · intro i h1 h2 h3
    obtain ⟨h4, h5⟩ := h8.back i h1 (by rw [h2]; decide) h3
    rcases h5 with h5 | h5
    · exfalso
      have h7 := (h8.stl i h1 h5 h4).1
      unfold Snap.role at h2
      rw [h7] at h2
      exact absurd (h5.symm.trans h2) (by decide)
    · have h6 := h8.free i h1 h5 h4
      rw [(endReg_role _).1] at h5
      (try dsimp only at h6 h4)
      rw [endReg_free h5] at h6 h4
      exact ⟨h5, h4, h6⟩
  · intro i
    by_cases h1 : i = ld
    · subst h1
      refine ⟨fun _ => ⟨by rw [h.lead]; decide, h.lab⟩, fun _ => ⟨by rw [hld]; decide, ?_⟩⟩
      rw [h8.lead.1]; exact hl
    · constructor
      · rintro ⟨h2, h3⟩
        obtain ⟨h4, h5⟩ := h8.back i h1 h2 h3
        rw [(endReg_role _).2] at h4
        rw [(endReg_role _).1] at h5
        refine ⟨?_, h4⟩
        unfold Snap.role
        rcases h5 with h5 | h5 <;> rw [h5] <;> decide
      · rintro ⟨h2, h3⟩
        cases h4 : S.role i with
        | neu => exact absurd h4 h2
        | lead => exact absurd (h.only i h4 h3) h1
        | stl =>
          have h5 := (h8.stl i h1 ((endReg_role _).1.trans h4) ((endReg_role _).2.trans h3)).1
          unfold Snap.role; rw [h5]
          exact ⟨by rw [show ({ endReg (S.reg i) with T := T' } : Reg).role = _ from
            (endReg_role _).1.trans h4]; decide, (endReg_role _).2.trans h3⟩
        | free =>
          have h5 := (h8.free i h1 ((endReg_role _).1.trans h4) ((endReg_role _).2.trans h3)).1
          unfold Snap.role; rw [h5]
          exact ⟨by rw [show ({ endReg (S.reg i) with T := T' } : Reg).role = _ from
            (endReg_role _).1.trans h4]; decide, (endReg_role _).2.trans h3⟩
  · intro i h1 h2
    obtain ⟨h3, h5, h4⟩ := hstl i (Or.inr ⟨h1, h2⟩)
    have h6 := h.rest i (by rw [h4]; decide)
    have h7 := h.rest2 i (by rw [h4]; decide)
    rw [h3]; exact ⟨h.home i h4, ⟨h6.2.2.1, h7.1, h6.2.2.2.2, h7.2⟩, fun _ => ⟨rfl, h5⟩⟩

/-- The coverer `i₀` gives up its second home, and `m` settles there. -/
theorem res_hit {Y : Reg} (hG : S'.G = S.G) (h : TreeOk S N T l ld b) {T' : ℕ} (hr : Y.role = .lead)
    (hl : Y.lab = l) {i₀ m : Fin k} (hi : S.role i₀ = .stl) (hil : (S.reg i₀).lab = l)
    (hi2 : (S.reg i₀).two = true) (hib : sitePos S (i₀, true) = some b) (hm : S.role m = .free)
    (hml : (S.reg m).lab = l) (hp : S'.pos m = b)
    (h8 : Slot8 S S' l ld b (fun i => endReg (hitReg l N S.reg i₀ (some m) i)) T' Y) :
    Res S S' l ld b T' (swap i₀ m) Y := by
  have hld : S'.role ld = .lead := by unfold Snap.role; rw [h8.lead.1]; exact hr
  have him : i₀ ≠ m := by intro g; rw [g, hm] at hi; cases hi
  have hild : i₀ ≠ ld := by intro g; rw [g, h.lead] at hi; cases hi
  have hmld : m ≠ ld := by intro g; rw [g, h.lead] at hm; cases hm
  have e0 : endReg (hitReg l N S.reg i₀ (some m) i₀) = single (S.reg i₀) := by
    unfold hitReg endReg
    rw [ite_eq_left (rfl : i₀ = i₀), ite_eq_left ⟨hi, hi2, rfl⟩]; rfl
  have em : endReg (hitReg l N S.reg i₀ (some m) m) = stlReg (S.reg m).id l N 0 (S.reg i₀).rec1 := by
    unfold hitReg
    rw [ite_eq_right him.symm, ite_eq_left rfl]
    exact endReg_plain rfl
  have eo : ∀ i, i ≠ i₀ → i ≠ m → endReg (hitReg l N S.reg i₀ (some m) i) = endReg (S.reg i) := by
    intro i h1 h2
    unfold hitReg
    rw [ite_eq_right h1, ite_eq_right (fun g => h2 (Option.some.inj g))]
  have r0 : S'.reg i₀ = { single (S.reg i₀) with T := T' } ∧ S'.pos i₀ = S.pos i₀ := by
    have := h8.stl i₀ hild (by rw [e0]; exact hi) (by rw [e0]; exact hil)
    (try dsimp only at this); rwa [e0] at this
  have rm : S'.reg m = stlReg (S.reg m).id l N T' (S.reg i₀).rec1 := by
    have := (h8.stl m hmld (by rw [em]; rfl) (by rw [em]; rfl)).1
    (try dsimp only at this); rw [em] at this; exact this
  have hstl : ∀ i, i ≠ i₀ → i ≠ m →
      (S.role i = .stl ∧ (S.reg i).lab = l) ∨ (S'.role i = .stl ∧ (S'.reg i).lab = l) →
      S'.reg i = { S.reg i with T := T' } ∧ S'.pos i = S.pos i ∧ S.role i = .stl := by
    intro i g1 g2 hh
    have key : i ≠ ld → (S.reg i).role = .stl → (S.reg i).lab = l →
        S'.reg i = { S.reg i with T := T' } ∧ S'.pos i = S.pos i ∧ S.role i = .stl := by
      intro h3 h1 h2
      obtain ⟨h4, h5⟩ := h8.stl i h3 (by rw [eo i g1 g2]; exact (endReg_role _).1.trans h1)
        (by rw [eo i g1 g2]; exact (endReg_role _).2.trans h2)
      (try dsimp only at h4)
      rw [eo i g1 g2, endReg_plain (h.home i h1).2.2] at h4
      exact ⟨h4, h5, h1⟩
    rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact key (by intro h4; rw [h4, h.lead] at h1; cases h1) h1 h2
    · have h3 : i ≠ ld := by intro h4; rw [h4, hld] at h1; cases h1
      obtain ⟨h4, h5⟩ := h8.back i h3 (by rw [h1]; decide) h2
      rcases h5 with h5 | h5
      · rw [eo i g1 g2] at h4 h5
        exact key h3 ((endReg_role _).1.symm.trans h5) ((endReg_role _).2.symm.trans h4)
      · exfalso
        have h7 := (h8.free i h3 h5 h4).1
        unfold Snap.role at h1
        rw [h7] at h1
        exact absurd (h5.symm.trans h1) (by decide)
  refine ⟨moved_swap hG hi hil hi2 hib (by rw [hm]; decide) r0.1 r0.2 rm hp
    fun i g1 g2 hh => ⟨T', (hstl i g1 g2 hh).1, (hstl i g1 g2 hh).2.1⟩, h8.lead, ?_, ?_, ?_⟩
  · intro i h1 h2 h3
    have g1 : i ≠ i₀ := by
      intro g; unfold Snap.role at h2; rw [g, r0.1] at h2; exact absurd (hi.symm.trans h2) (by decide)
    have g2 : i ≠ m := by intro g; unfold Snap.role at h2; rw [g, rm] at h2; cases h2
    obtain ⟨h4, h5⟩ := h8.back i h1 (by rw [h2]; decide) h3
    rcases h5 with h5 | h5
    · exfalso
      have h7 := (h8.stl i h1 h5 h4).1
      unfold Snap.role at h2
      rw [h7] at h2
      exact absurd (h5.symm.trans h2) (by decide)
    · have h6 := h8.free i h1 h5 h4
      (try dsimp only at h6 h4 h5)
      rw [eo i g1 g2] at h6 h4 h5
      rw [(endReg_role _).1] at h5
      rw [endReg_free h5] at h6 h4
      exact ⟨h5, h4, h6⟩
  · intro i
    by_cases h1 : i = ld
    · subst h1
      refine ⟨fun _ => ⟨by rw [h.lead]; decide, h.lab⟩, fun _ => ⟨by rw [hld]; decide, ?_⟩⟩
      rw [h8.lead.1]; exact hl
    by_cases g1 : i = i₀
    · subst g1
      refine ⟨fun _ => ⟨by rw [hi]; decide, hil⟩, fun _ => ⟨?_, by rw [r0.1]; exact hil⟩⟩
      unfold Snap.role; rw [r0.1]; exact fun g => absurd (hi.symm.trans g) (by decide)
    by_cases g2 : i = m
    · subst g2
      refine ⟨fun _ => ⟨by rw [hm]; decide, hml⟩, fun _ => ⟨?_, by rw [rm]; rfl⟩⟩
      unfold Snap.role; rw [rm]; exact fun g => by cases g
    · constructor
      · rintro ⟨h2, h3⟩
        obtain ⟨h4, h5⟩ := h8.back i h1 h2 h3
        rw [eo i g1 g2] at h4 h5
        rw [(endReg_role _).2] at h4
        rw [(endReg_role _).1] at h5
        refine ⟨?_, h4⟩
        unfold Snap.role
        rcases h5 with h5 | h5 <;> rw [h5] <;> decide
      · rintro ⟨h2, h3⟩
        cases h4 : S.role i with
        | neu => exact absurd h4 h2
        | lead => exact absurd (h.only i h4 h3) h1
        | stl =>
          obtain ⟨h5, -, -⟩ := hstl i g1 g2 (Or.inl ⟨h4, h3⟩)
          unfold Snap.role; rw [h5]
          exact ⟨fun g => absurd (h4.symm.trans g) (by decide), h3⟩
        | free =>
          have h5 := (h8.free i h1 (by rw [eo i g1 g2]; exact (endReg_role _).1.trans h4)
            (by rw [eo i g1 g2]; exact (endReg_role _).2.trans h3)).1
          (try dsimp only at h5)
          rw [eo i g1 g2, endReg_free h4] at h5
          unfold Snap.role; rw [h5]
          exact ⟨fun g => absurd (h4.symm.trans g) (by decide), h3⟩
  · intro i h1 h2
    by_cases g1 : i = i₀
    · have h6 := h.rest i₀ (by rw [hi]; decide)
      have h7 := h.rest2 i₀ (by rw [hi]; decide)
      rw [g1, r0.1]
      exact ⟨⟨rfl, Nat.zero_le _, rfl⟩, ⟨h6.2.2.1, h7.1, h6.2.2.2.2, h7.2⟩, fun g => by cases g⟩
    by_cases g2 : i = m
    · rw [g2, rm]; exact ⟨⟨rfl, Nat.zero_le _, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, fun g => by cases g⟩
    · obtain ⟨h3, h5, h4⟩ := hstl i g1 g2 (Or.inr ⟨h1, h2⟩)
      have h6 := h.rest i (by rw [h4]; decide)
      have h7 := h.rest2 i (by rw [h4]; decide)
      rw [h3]; exact ⟨h.home i h4, ⟨h6.2.2.1, h7.1, h6.2.2.2.2, h7.2⟩, fun _ => ⟨rfl, h5⟩⟩
end Ok
end


/-! ## The slot in the modes RET and UNCOVER -/

theorem rd_congr {a a' : Reg} (h1 : a.lab = a'.lab) (h2 : a.got = a'.got) (co : List Reg) (r : ℕ) :
    rd a co r = rd a' co r := by
  unfold rd; rw [h1, h2]

section
variable {sn : ℕ → Snap n D k} {N T₀ l : ℕ} {ld : Fin k} {b : Fin n}

theorem rec_first {a : Reg} (T : ℕ) : recHere (midReg a T 0) = a.rec0 ∨ a.here = 2 := by
  by_cases h : a.here = 2
  · exact Or.inr h
  · left
    unfold recHere midReg hereAt
    dsimp only
    cases h2 : a.two <;> simp [h]

/-- In round 0 the leader at the first home of `i` reads its record. -/
theorem read0 (h : TreeOk (sn 0) N T₀ l ld b) {i : Fin k} (hw : OwnSite (sn 0) l (i, false))
    (hp : sitePos (sn 0) (i, false) = some b) {Z : Reg} (hl : Z.lab = l) (hg : Z.got = false)
    (hg0 : ((sn 0).reg ld).got = false) {co : List Reg} (hco : CoOf (sn 0) ld co) (t : ℕ) :
    ∃ c : Reg, rd { Z with T := t } co 0 = some c ∧ c.here = 1 ∧ recHere c = siteRec (sn 0) (i, false) := by
  have h1 : i ≠ ld := by
    intro g; have := hw.1.1; dsimp only at this; rw [g, h.lead] at this; cases this
  have h2 : ((sn 0).reg i).here = 1 := (h.home i hw.1.1).1
  refine ⟨midReg ((sn 0).reg i) T₀ 0, ?_, ?_, ?_⟩
  · rw [rd_congr (a := { Z with T := t }) (a' := { (sn 0).reg ld with T := t }) (hl.trans h.lab.symm) (hg.trans hg0.symm)]
    refine h.st.rd_own h.cast (Or.inl rfl) hg0 h.lead i h1 hw.1.1 hw.2 ?_ ?_ hco t
    · exact Option.some.inj (by unfold midPos; split <;> exact hp)
    · intro i' g1 g2 g3 g4
      have g5 : sitePos (sn 0) (i', false) = some b := by
        unfold midPos at g4
        rw [← g4]; split <;> rfl
      have := h.apart (i', false) (i, false) b ⟨g2, fun g => by cases g⟩ hw.1 g5 hp
      exact congrArg Prod.fst this
  · unfold midReg hereAt; dsimp only; split
    · rfl
    · exact h2
  · rcases rec_first (a := (sn 0).reg i) T₀ with g | g
    · exact g
    · rw [h2] at g; cases g

/-- In round 0 the leader at a second home reads nothing. -/
theorem read0_none (h : TreeOk (sn 0) N T₀ l ld b) {i : Fin k} (hw : OwnSite (sn 0) l (i, true))
    (hp : sitePos (sn 0) (i, true) = some b) {Z : Reg} (hl : Z.lab = l) (hg : Z.got = false)
    (hg0 : ((sn 0).reg ld).got = false) {co : List Reg} (hco : CoOf (sn 0) ld co) (t : ℕ) :
    rd { Z with T := t } co 0 = none := by
  rw [rd_congr (a := { Z with T := t }) (a' := { (sn 0).reg ld with T := t }) (hl.trans h.lab.symm) (hg.trans hg0.symm)]
  refine h.st.rd_none ?_ hco t
  intro i' g1 g2 g3 g4
  have g5 : sitePos (sn 0) (i', false) = some b := by
    unfold midPos at g4
    rw [← g4]; split <;> rfl
  have := h.apart (i', false) (i, true) b ⟨g2, fun g => by cases g⟩ hw.1 g5 hp
  exact absurd (congrArg Prod.snd this) (by simp)

/-- Only the coverer of the second home is there in rounds 4 and 5. -/
theorem uniq45 (h : TreeOk (sn 0) N T₀ l ld b) {i : Fin k} (hw : OwnSite (sn 0) l (i, true))
    (hp : sitePos (sn 0) (i, true) = some b) (q : ℕ) (hq : q = 4 ∨ q = 5) :
    midPos (sn 0) ((sn 0).reg i) ((sn 0).pos i) q = b ∧
    ∀ i', i' ≠ ld → ((sn 0).reg i').role = .stl → ((sn 0).reg i').lab = l →
      midPos (sn 0) ((sn 0).reg i') ((sn 0).pos i') q = b → i' = i := by
  have h2 : ((sn 0).reg i).two = true := hw.1.2 rfl
  constructor
  · have := h.mid_pos i hw.1.1 q hq
    rw [h2] at this
    exact Option.some.inj (this.symm.trans hp)
  · intro i' _ g2 g3 g4
    have g5 := h.mid_pos i' g2 q hq
    rw [g4] at g5
    have := h.apart (i', ((sn 0).reg i').two) (i, true) b ⟨g2, fun g => g⟩ hw.1 g5 hp
    exact congrArg Prod.fst this

/-- In round 4 the leader at the second home of `i` reads its record. -/
theorem read4 (h : TreeOk (sn 0) N T₀ l ld b) {i : Fin k} (hw : OwnSite (sn 0) l (i, true))
    (hp : sitePos (sn 0) (i, true) = some b) {Z : Reg} (hg : Z.got = false)
    (hr : Z.role = .lead) (h4 : St (sn 0) (sn 4) l ld (sn 0).reg (sn 0).pos b (T₀ + 4) 4 Z)
    {co : List Reg} (hco : CoOf (sn 4) ld co) (t : ℕ) :
    rd { Z with T := t } co 4 = some (midReg ((sn 0).reg i) (T₀ + 4) 4) ∧
      (midReg ((sn 0).reg i) (T₀ + 4) 4).here = 2 ∧
      recHere (midReg ((sn 0).reg i) (T₀ + 4) 4) = siteRec (sn 0) (i, true) := by
  have h1 : i ≠ ld := by
    intro g; have := hw.1.1; dsimp only at this; rw [g, h.lead] at this; cases this
  have h2 : ((sn 0).reg i).two = true := hw.1.2 rfl
  obtain ⟨g1, g2⟩ := uniq45 h hw hp 4 (Or.inl rfl)
  refine ⟨h4.rd_own h.cast (Or.inr rfl) hg hr i h1 hw.1.1 hw.2 g1 g2 hco t, ?_, ?_⟩
  · simp [midReg, h2, hereAt]
  · simp [recHere, midReg, h2, hereAt, siteRec]

/-- **RET below the root**: the leader and its robots move to the parent. -/
theorem ret_slot (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ l ld b)
    (hcar : ((sn 0).reg ld).carry = true) (hgot : ((sn 0).reg ld).got = false)
    (hpr : ((sn 0).reg ld).probe = 0) (hcl : ((sn 0).reg ld).claim = 0)
    (hm : ((sn 0).reg ld).mode = .ret) (hd : ((sn 0).reg ld).dep ≠ 0) {w : Site k}
    (hw : OwnSite (sn 0) l w) (hp : sitePos (sn 0) w = some b) :
    Res (sn 0) (sn 8) l ld b (T₀ + 8) id
      { (sn 0).reg ld with got := true, mv := (siteRec (sn 0) w).par, dmv := 2 } := by
  have h1 := hsn.lo
  have h2 := hsn.hi
  obtain ⟨hN, -, -, -, hc⟩ := h.rest ld (by rw [h.lead]; decide)
  have hW : ∀ r, 0 < r → Waits ((sn 0).reg ld) r :=
    fun r hr => ⟨h.lead, hcar, hpr, hcl, Or.inr (Or.inr (Or.inl ⟨hm, Or.inl hd⟩))⟩
  refine res_id (hsn.graph 8 le_rfl) h h.lead h.lab ?_
  obtain ⟨i, c⟩ := w
  cases c with
  | false =>
    refine slot_first (Y₀ := (sn 0).reg ld) hsn h.cast h.ways (fun i _ => h.free_pos i) h.st h.lead hc hN
      h.lab rfl rfl hc hW ?_
    intro co hco deg rv
    obtain ⟨c, g1, -, g3⟩ := read0 h hw hp h.lab hgot hgot hco T₀
    rw [leader_ret (Y := { (sn 0).reg ld with T := T₀ }) (T := T₀) hN rfl (by omega) (by omega) hpr hcl hm hd g1, g3]
  | true =>
    have h5 := slot_to5 (Y₀ := (sn 0).reg ld) (Z := (sn 0).reg ld)
      (Y := { (sn 0).reg ld with got := true, mv := (siteRec (sn 0) (i, true)).par, dmv := 2 })
      hsn h.cast h.st h.lead hc hN h.lab rfl hc hW (fun co hco deg rv =>
        leader_wait (Y := { (sn 0).reg ld with T := T₀ }) (T := T₀) hN rfl (by omega)
          (fun g => by rw [show ({ (sn 0).reg ld with T := T₀ } : Reg).mode = _ from hm] at g; cases g)
          (by omega) ⟨h.lead, hcar, hpr, hcl, Or.inr (Or.inr (Or.inl ⟨hm, Or.inl hd⟩))⟩
          (Or.inr (read0_none h hw hp h.lab hgot hgot hco T₀))) h.lab rfl (fun h4 co hco deg rv => by
        obtain ⟨g1, -, g3⟩ := read4 h hw hp hgot h.lead h4 hco (T₀ + 4)
        rw [leader_ret (Y := { (sn 0).reg ld with T := T₀ + 4 }) (T := T₀ + 4) hN rfl (by omega)
          (by omega) hpr hcl hm hd g1, g3])
    exact slot_tail (r := 5) hsn h.cast h.ways (fun i _ => h.free_pos i) hN (Or.inl rfl) hW (Or.inl hc)
      (by omega) 2 (by omega) h5

/-- The next port of a tour with the leader register `Z` at a node with the record `R`. -/
def nextQ (Z : Reg) (R : NodeRec) : Option ℕ := if Z.down then R.kid else Z.nx

/-- The register of an UNCOVER leader after it has read a record. -/
theorem visit_spec (Z h : Reg) (hm : Z.mode = .uncover) (hmv : Z.mv = none) :
    let Y := visitRes Z h
    (Y.role = Z.role ∧ Y.carry = Z.carry ∧ Y.probe = Z.probe ∧ Y.claim = Z.claim ∧ Y.lab = Z.lab ∧
      Y.id = Z.id ∧ Y.N = Z.N ∧ Y.got = true ∧ Y.s = Z.s ∧ Y.t = Z.t ∧
      Y.cmd = if h.here = 2 then .unpair else Z.cmd) ∧
    ((∃ p, nextQ Z (recHere h) = some p ∧ Y.mode = .uncover ∧ Y.ev = Z.ev ∧ Y.mv = some p ∧
        newDep Y = Z.dep + 1 ∧ Y.down = true) ∨
      (nextQ Z (recHere h) = none ∧ Z.dep ≠ 0 ∧ Y.mode = .uncover ∧ Y.ev = Z.ev ∧
        Y.mv = (recHere h).par ∧ (Y.mv ≠ none → newDep Y = Z.dep - 1) ∧ Y.down = false ∧
        Y.nx = (recHere h).sib) ∨
      (nextQ Z (recHere h) = none ∧ Z.dep = 0 ∧ Y.mv = none ∧ newDep Y = 0 ∧
        ((Z.ev = .quota ∧ Y.mode = .cover ∧ Y.ev = .no ∧ Y.down = true ∧ Y.pend = false ∧
            Y.wait = false) ∨
          (Z.ev ≠ .quota ∧ Y.mode = .idle ∧ Y.ev = Z.ev)))) := by
  intro Y
  have hY : Y = visitRes Z h := rfl
  clear_value Y
  unfold visitRes tourStep at hY
  unfold nextQ
  by_cases h1 : h.here = 2
  · simp only [h1, ite_true, issue] at hY ⊢
    cases hq : (if Z.down = true then (recHere h).kid else Z.nx) with
    | some p =>
      rw [hq] at hY
      subst hY
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        Or.inl ⟨p, rfl, hm, rfl, rfl, rfl, rfl⟩⟩
    | none =>
      rw [hq] at hY
      dsimp only at hY
      by_cases h2 : Z.dep = 0
      · simp only [h2, beq_self_eq_true, ite_true] at hY
        by_cases h3 : Z.ev = .quota
        · rw [ite_eq_left h3] at hY
          subst hY
          exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Or.inr (Or.inr
            ⟨rfl, h2, hmv, by simp [newDep, startTour, hmv, h2], Or.inl ⟨h3, rfl, rfl, rfl, rfl, rfl⟩⟩)⟩
        · rw [ite_eq_right h3] at hY
          subst hY
          exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Or.inr (Or.inr
            ⟨rfl, h2, hmv, by simp [newDep, hmv, h2], Or.inr ⟨h3, rfl, rfl⟩⟩)⟩
      · simp only [beq_eq_false_iff_ne.2 h2, Bool.false_eq_true, ite_false] at hY
        subst hY
        refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Or.inr (Or.inl
            ⟨rfl, h2, hm, rfl, rfl, fun g => ?_, rfl, rfl⟩)⟩
        unfold newDep goUp at *
        dsimp only at g ⊢
        cases hp : (recHere h).par with
        | none => exact absurd hp g
        | some p => simp
  · simp only [h1, ite_false] at hY ⊢
    cases hq : (if Z.down = true then (recHere h).kid else Z.nx) with
    | some p =>
      rw [hq] at hY
      subst hY
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        Or.inl ⟨p, rfl, hm, rfl, rfl, rfl, rfl⟩⟩
    | none =>
      rw [hq] at hY
      dsimp only at hY
      by_cases h2 : Z.dep = 0
      · simp only [h2, beq_self_eq_true, ite_true] at hY
        by_cases h3 : Z.ev = .quota
        · rw [ite_eq_left h3] at hY
          subst hY
          exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Or.inr (Or.inr
            ⟨rfl, h2, hmv, by simp [newDep, startTour, hmv, h2], Or.inl ⟨h3, rfl, rfl, rfl, rfl, rfl⟩⟩)⟩
        · rw [ite_eq_right h3] at hY
          subst hY
          exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Or.inr (Or.inr
            ⟨rfl, h2, hmv, by simp [newDep, hmv, h2], Or.inr ⟨h3, rfl, rfl⟩⟩)⟩
      · simp only [beq_eq_false_iff_ne.2 h2, Bool.false_eq_true, ite_false] at hY
        subst hY
        refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Or.inr (Or.inl
            ⟨rfl, h2, hm, rfl, rfl, fun g => ?_, rfl, rfl⟩)⟩
        unfold newDep goUp at *
        dsimp only at g ⊢
        cases hp : (recHere h).par with
        | none => exact absurd hp g
        | some p => simp

theorem visit_waits {Z h : Reg} (hm : Z.mode = .uncover) (hmv : Z.mv = none) (hr : Z.role = .lead)
    (hcar : Z.carry = true) (hpr : Z.probe = 0) (hcl : Z.claim = 0) (r : ℕ) :
    Waits (visitRes Z h) r := by
  obtain ⟨⟨g1, g2, g3, g4, -⟩, g5⟩ := visit_spec Z h hm hmv
  refine ⟨g1.trans hr, g2.trans hcar, g3.trans hpr, g4.trans hcl, ?_⟩
  rcases g5 with ⟨p, -, g, -⟩ | ⟨-, -, g, -⟩ | ⟨-, -, -, -, ⟨-, g, -, -, g6, g7⟩ | ⟨-, g, -⟩⟩
  · exact Or.inr (Or.inr (Or.inr g))
  · exact Or.inr (Or.inr (Or.inr g))
  · exact Or.inr (Or.inl ⟨g, g7, g6⟩)
  · exact Or.inl g

/-- The tree after the leader has settled at the second home of `i₀`. -/
structure Settled (S S' : Snap n D k) (l N : ℕ) (ld i₀ : Fin k) (b : Fin n) (T : ℕ) : Prop where
  own : OwnSite S l (i₀, true)
  at' : sitePos S (i₀, true) = some b
  nofree : ∀ i, S.role i = .free → (S.reg i).lab ≠ l
  stl : ∀ i, i ≠ ld → S.role i = .stl → (S.reg i).lab = l →
    S'.reg i = { endReg (hitReg l N S.reg i₀ none i) with T := T } ∧ S'.pos i = S.pos i
  back : ∀ i, i ≠ ld → S'.role i ≠ .neu → (S'.reg i).lab = l → (S.reg i).lab = l ∧ S.role i = .stl
  lead : S'.reg ld = stlReg (S.reg ld).id l N T (S.reg i₀).rec1 ∧ S'.pos ld = b

theorem unStart_spec (Y : Reg) (hm : Y.mode = .uncover ∨ (Y.mode = .ret ∧ Y.dep = 0))
    (hg : Y.got = false) (hmv : Y.mv = none) :
    let Z := unStart Y
    Z.mode = .uncover ∧ Z.mv = none ∧ Z.role = Y.role ∧ Z.carry = Y.carry ∧ Z.probe = Y.probe ∧
      Z.claim = Y.claim ∧ Z.lab = Y.lab ∧ Z.id = Y.id ∧ Z.N = Y.N ∧ Z.got = false ∧ Z.s = Y.s ∧
      Z.t = Y.t ∧ Z.cmd = Y.cmd ∧ Z.ev = Y.ev ∧ Z.dep = Y.dep ∧
      ((Z.down = Y.down ∧ Z.nx = Y.nx ∧ Y.mode = .uncover) ∨ (Z.down = true ∧ Y.dep = 0 ∧ Y.mode = .ret)) := by
  intro Z
  have hZ : Z = unStart Y := rfl
  clear_value Z
  unfold unStart at hZ
  rcases hm with hm | ⟨hm, hd⟩
  · rw [ite_eq_right (fun g => by rw [hm] at g; cases g.1)] at hZ
    subst hZ
    exact ⟨hm, hmv, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hg, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, hm⟩⟩
  · rw [ite_eq_left ⟨hm, hd⟩] at hZ
    subst hZ
    exact ⟨rfl, hmv, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨rfl, hd, hm⟩⟩

/-- **UNCOVER** (and RET at the root): the slot is one step of the tour, and after it the node is a
first home; or the leader has settled there. -/
theorem unc_slot (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ l ld b)
    (hcar : ((sn 0).reg ld).carry = true) (hgot : ((sn 0).reg ld).got = false)
    (hmv : ((sn 0).reg ld).mv = none)
    (hpr : ((sn 0).reg ld).probe = 0) (hcl : ((sn 0).reg ld).claim = 0)
    (hm : ((sn 0).reg ld).mode = .uncover ∨ (((sn 0).reg ld).mode = .ret ∧ ((sn 0).reg ld).dep = 0))
    {w : Site k} (hw : OwnSite (sn 0) l w) (hp : sitePos (sn 0) w = some b) :
    (∃ σ c, recHere c = siteRec (sn 0) w ∧
      Res (sn 0) (sn 8) l ld b (T₀ + 8) σ (visitRes (unStart ((sn 0).reg ld)) c) ∧
      (σ w).2 = false ∧ ∀ x : Site k, x.2 = false → σ x = x) ∨
    ∃ i₀, Settled (sn 0) (sn 8) l N ld i₀ b (T₀ + 8) := by
  have h1 := hsn.lo
  have h2 := hsn.hi
  obtain ⟨hN, -, -, -, hc⟩ := h.rest ld (by rw [h.lead]; decide)
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, -⟩ :=
    unStart_spec ((sn 0).reg ld) hm hgot hmv
  have hZT : ∀ t, unStart { (sn 0).reg ld with T := t } = { unStart ((sn 0).reg ld) with T := t } :=
    fun t => unStart_T t
  have hZZ : ∀ t, unStart { unStart ((sn 0).reg ld) with T := t } =
      { unStart ((sn 0).reg ld) with T := t } := by
    intro t
    rw [unStart, ite_eq_right]
    intro g; rw [show ({ unStart ((sn 0).reg ld) with T := t } : Reg).mode = _ from z1] at g; cases g.1
  generalize unStart ((sn 0).reg ld) = Z at *
  have hW : ∀ c r, Waits (visitRes Z c) r := fun c r =>
    visit_waits z1 z2 (z3.trans h.lead) (z4.trans hcar) (z5.trans hpr) (z6.trans hcl) r
  have hrole : ∀ c, (visitRes Z c).role = .lead := fun c => (hW c 0).1
  have sp := fun c => (visit_spec Z c z1 z2).1
  have hl0 : ∀ co, ∀ deg rv, leader deg rv { (sn 0).reg ld with T := T₀ } co 0 =
      (uncoverStep { Z with T := T₀ } co 0, none) := by
    intro co deg rv
    rw [leader_unc (Y := { (sn 0).reg ld with T := T₀ }) (T := T₀) hN rfl (by omega) (by omega) hpr hcl
      (hm.imp id fun g => ⟨g.1, g.2, rfl⟩), hZT]
  obtain ⟨i, c⟩ := w
  cases c with
  | false =>
    left
    have hh : ((sn 0).reg i).here = 1 := (h.home i hw.1.1).1
    refine ⟨id, midReg ((sn 0).reg i) T₀ 0, ?_, ?_, rfl, fun _ _ => rfl⟩
    · rcases rec_first (a := (sn 0).reg i) T₀ with g | g
      · exact g
      · rw [hh] at g; cases g
    have hh2 : (midReg ((sn 0).reg i) T₀ 0).here = 1 := by
      unfold midReg hereAt; dsimp only; split
      · rfl
      · exact hh
    refine res_id (hsn.graph 8 le_rfl) h (hrole _) ((sp _).2.2.2.2.1.trans (z7.trans h.lab)) ?_
    have hcY : (visitRes Z (midReg ((sn 0).reg i) T₀ 0)).cmd = .no := by
      rw [(sp _).2.2.2.2.2.2.2.2.2.2, hh2, ite_eq_right (by decide)]; exact z13.trans hc
    refine slot_first (Y₀ := (sn 0).reg ld) hsn h.cast h.ways (fun i _ => h.free_pos i) h.st h.lead hc
      ((sp _).2.2.2.2.2.2.1.trans (z9.trans hN)) ((sp _).2.2.2.2.1.trans (z7.trans h.lab))
      ((sp _).2.2.2.2.2.1.trans z8) (sp _).2.2.2.2.2.2.2.1 hcY (fun r _ => hW _ r) ?_
    intro co hco deg rv
    have g1 : rd { Z with T := T₀ } co 0 = some (midReg ((sn 0).reg i) T₀ 0) := by
      have h1 : i ≠ ld := by
        intro g; have := hw.1.1; dsimp only at this; rw [g, h.lead] at this; cases this
      rw [rd_congr (a := { Z with T := T₀ }) (a' := { (sn 0).reg ld with T := T₀ }) z7 (z10.trans hgot.symm)]
      refine h.st.rd_own h.cast (Or.inl rfl) hgot h.lead i h1 hw.1.1 hw.2 ?_ ?_ hco T₀
      · exact Option.some.inj (by unfold midPos; split <;> exact hp)
      · intro i' g1 g2 g3 g4
        have g5 : sitePos (sn 0) (i', false) = some b := by
          unfold midPos at g4
          rw [← g4]; split <;> rfl
        exact congrArg Prod.fst (h.apart (i', false) (i, false) b ⟨g2, fun g => by cases g⟩ hw.1 g5 hp)
    rw [hl0, uncover_visit g1 (fun g => by rw [hh2] at g; cases g), visitRes_T]
  | true =>
    have hi1 : i ≠ ld := by
      intro g; have := hw.1.1; dsimp only at this; rw [g, h.lead] at this; cases this
    have hi2 : ((sn 0).reg i).two = true := hw.1.2 rfl
    have hWZ : ∀ r, 0 < r → Waits Z r := fun r _ =>
      ⟨z3.trans h.lead, z4.trans hcar, z5.trans hpr, z6.trans hcl, Or.inr (Or.inr (Or.inr z1))⟩
    have hZ0 : ∀ co, CoOf (sn 0) ld co → ∀ deg rv, leader deg rv { (sn 0).reg ld with T := T₀ } co 0 =
        ({ Z with T := T₀ }, none) := by
      intro co hco deg rv
      rw [hl0, uncover_none (read0_none h hw hp (z7.trans h.lab) z10 hgot hco T₀)]
    have hl4 : ∀ co, ∀ deg rv, leader deg rv { Z with T := T₀ + 4 } co 4 =
        (uncoverStep { Z with T := T₀ + 4 } co 4, none) := by
      intro co deg rv
      rw [leader_unc (Y := { Z with T := T₀ + 4 }) (T := T₀ + 4) (z9.trans hN) rfl (by omega) (by omega)
        (z5.trans hpr) (z6.trans hcl) (Or.inl z1), hZZ]
    obtain ⟨u1, u2⟩ := uniq45 h hw hp 5 (Or.inr rfl)
    by_cases hfr : ∃ m, ((sn 0).reg m).role = .free ∧ ((sn 0).reg m).lab = l
    · left
      -- the least unsettled robot
      obtain ⟨m, ⟨m1, m2⟩, m3⟩ : ∃ m, (((sn 0).reg m).role = .free ∧ ((sn 0).reg m).lab = l) ∧
          ∀ i, (((sn 0).reg i).role = .free ∧ ((sn 0).reg i).lab = l) →
            ((sn 0).reg m).id ≤ ((sn 0).reg i).id := by
        classical
        obtain ⟨m, hm1, hm2⟩ := Finset.exists_min_image
          (Finset.univ.filter fun i => ((sn 0).reg i).role = .free ∧ ((sn 0).reg i).lab = l)
          (fun i => ((sn 0).reg i).id) (by obtain ⟨m, hm⟩ := hfr; exact ⟨m, by simpa using hm⟩)
        exact ⟨m, by simpa using hm1, fun i hi => hm2 i (by simpa using hi)⟩
      have hmld : m ≠ ld := by
        intro g; have := h.lead; unfold Snap.role at this; rw [← g, m1] at this; cases this
      have hmi : m ≠ i := by
        intro g; have := hw.1.1; unfold Snap.role at this; dsimp only at this; rw [← g, m1] at this
        cases this
      refine ⟨swap i m, midReg ((sn 0).reg i) (T₀ + 4) 4, ?_, ?_, by simp [swap], fun x hx => ?_⟩
      · simp [recHere, midReg, hi2, hereAt, siteRec]
      · have hh2 : (midReg ((sn 0).reg i) (T₀ + 4) 4).here = 2 := by simp [midReg, hi2, hereAt]
        have hcY : (visitRes Z (midReg ((sn 0).reg i) (T₀ + 4) 4)).cmd = .unpair := by
          rw [(sp _).2.2.2.2.2.2.2.2.2.2, hh2, ite_eq_left rfl]
        have h5 := slot_to5 (Y₀ := (sn 0).reg ld) (Z := Z)
          (Y := visitRes Z (midReg ((sn 0).reg i) (T₀ + 4) 4)) hsn h.cast h.st h.lead hc (z9.trans hN)
          (z7.trans h.lab) z8 (z13.trans hc) hWZ hZ0 ((sp _).2.2.2.2.1.trans (z7.trans h.lab))
          (sp _).2.2.2.2.2.1 (fun h4 co hco deg rv => by
            obtain ⟨g1, -, -⟩ := read4 h hw hp z10 (z3.trans h.lead) h4 hco (T₀ + 4)
            rw [hl4, uncover_visit g1 (fun _ g => ?_), visitRes_T]
            exact (h4.nfree_zero h.cast hco (z7.trans h.lab)).1 g m hmld m1 m2 (h.free_pos m m1 m2))
        have h8 := slot_hit (i₀ := i) (m := m) hsn h.cast h.ways (fun i _ => h.free_pos i) h.ids h5
          ((sp _).2.2.2.2.2.2.1.trans (z9.trans hN)) (sp _).2.2.2.2.2.2.2.1 hcY (fun r _ => hW _ r)
          hi1 hw.1.1 hw.2 hi2 u1 (fun i' g1 g2 g3 _ => u2 i' g1 g2 g3)
          ⟨hmld, m1, m2, fun i _ g2 g3 => m3 i ⟨g2, g3⟩⟩
        refine res_hit (hsn.graph 8 le_rfl) h (hrole _) ((sp _).2.2.2.2.1.trans (z7.trans h.lab))
          hw.1.1 hw.2 hi2 hp m1 m2 ?_ h8
        have em : endReg (hitReg l N (sn 0).reg i (some m) m) =
            stlReg ((sn 0).reg m).id l N 0 ((sn 0).reg i).rec1 := by
          unfold hitReg
          rw [ite_eq_right hmi, ite_eq_left rfl]
          exact endReg_plain rfl
        exact (h8.stl m hmld (by rw [em]; rfl) (by rw [em]; rfl)).2.trans
          (h.free_pos m m1 m2)
      · unfold swap
        rw [ite_eq_right]
        intro g; rw [g] at hx; cases hx
    · right
      have hf : ∀ i, i ≠ ld → ((sn 0).reg i).role = .free → ((sn 0).reg i).lab ≠ l :=
        fun i _ g1 g2 => hfr ⟨i, g1, g2⟩
      have h5 := slot_to5 (Y₀ := (sn 0).reg ld) (Z := Z)
        (Y := { stlReg Z.id l N 0 ((sn 0).reg i).rec1 with cmd := .unpair }) hsn h.cast h.st h.lead hc
        (z9.trans hN) (z7.trans h.lab) z8 (z13.trans hc) hWZ hZ0 rfl rfl (fun h4 co hco deg rv => by
          obtain ⟨g1, g2, g3⟩ := read4 h hw hp z10 (z3.trans h.lead) h4 hco (T₀ + 4)
          rw [hl4, uncover_settle g1 g2 ((h4.nfree_zero h.cast hco (z7.trans h.lab)).2
            (fun i' g4 g5 g6 => absurd g6 (hf i' g4 g5)))]
          unfold settleRes
          rw [g3]
          have e1 : ({ Z with T := T₀ + 4 } : Reg).lab = l := z7.trans h.lab
          have e2 : ({ Z with T := T₀ + 4 } : Reg).N = N := z9.trans hN
          rw [e1, e2]
          rfl)
      obtain ⟨q1, q2, q3, q4⟩ := slot_settle (i₀ := i) hsn h.cast h.ways hf h.ids h5 hi1 hw.1.1 hw.2 hi2 u1
        (fun i' g1 g2 g3 _ => u2 i' g1 g2 g3)
      refine ⟨i, hw, hp, fun i g1 g2 => ?_, q1, q2, by rw [q3, z8], q4⟩
      exact hfr ⟨i, g1, g2⟩
end


/-! ## The invariant of the leader after a slot -/

open Classical in
/-- The number of robots with the label `l`. -/
noncomputable def crew (S : Snap n D k) (l : ℕ) : ℕ :=
  (Finset.univ.filter fun i => S.role i ≠ .neu ∧ (S.reg i).lab = l).card

/-- The part of `LeadInv` that depends on the mode. -/
def ModeInv (S : Snap n D k) (j : ℕ) (ld : Fin k) (b : Fin n) (w r : Site k) (τ : Kids (Site k)) :
    Prop :=
  match (S.reg ld).mode with
  | .idle => IdleInv S j ld b w r τ
  | .cover => CoverInv S ld b w τ
  | .expand => ExpandInv S ld b w τ
  | .ret => RetInv S ld b w τ
  | .uncover => UncoverInv S ld b w τ
  | _ => False

section
variable {S S' : Snap n D k} {N l : ℕ} {ld : Fin k} {b b' : Fin n}

theorem crew_congr (h : ∀ i, (S'.role i ≠ .neu ∧ (S'.reg i).lab = l) ↔
    (S.role i ≠ .neu ∧ (S.reg i).lab = l)) : crew S' l = crew S l := by
  unfold crew
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact h i

/-- `LeadInv` for a leader that neither probes nor claims. -/
theorem leadInv_data {j : ℕ} (h : LeadInv S N j ld) (hp : (S.reg ld).probe = 0)
    (hc : (S.reg ld).claim = 0) : ∃ b w r τ, OwnSite S (S.reg ld).lab w ∧ sitePos S w = some b ∧
      S.pos ld = b ∧ TreeInv S (S.reg ld).lab none ((S.reg ld).ev = .meet) r τ ∧
      τ.sites.length = (S.reg ld).t ∧ crew S (S.reg ld).lab = (S.reg ld).s ∧ EventOk N (S.reg ld) ∧
      ModeInv S j ld b w r τ := by
  unfold LeadInv at h
  dsimp only at h
  obtain ⟨b, w, r, τ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  rw [ite_eq_right (by rw [hp, hc]; decide)] at h3
  rw [ite_eq_right (by rw [hc]; simp)] at h4
  rw [ite_eq_right (by rw [hc]; simp)] at h5
  rw [ite_eq_right (by rw [hc]; simp)] at h6
  refine ⟨b, w, r, τ, h1, h2, h3, h4, h5, h6, h7, ?_⟩
  unfold ModeInv
  exact h8

theorem leadInv_zero {j : ℕ} (h : LeadInv S N j ld)
    (hm : (S.reg ld).mode = .ret ∨ (S.reg ld).mode = .uncover ∨ (S.reg ld).mode = .idle) :
    (S.reg ld).probe = 0 ∧ (S.reg ld).claim = 0 ∧ Resting S ld (S.pos ld) := by
  unfold LeadInv at h
  dsimp only at h
  obtain ⟨b, w, r, τ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have key : (S.reg ld).probe = 0 ∧ (S.reg ld).claim = 0 ∧ Resting S ld b := by
    rcases hm with hm | hm | hm
    · rw [hm] at h8; exact ⟨h8.2.1, h8.2.2.1, h8.1⟩
    · rw [hm] at h8; exact ⟨h8.2.1, h8.2.2.1, h8.1⟩
    · rw [hm] at h8; exact ⟨h8.2.2.2.2.1, h8.2.2.2.2.2.1, h8.2.1⟩
  rw [ite_eq_right (by rw [key.1, key.2.1]; decide)] at h3
  rw [h3]; exact key

theorem res_resting {σ : Site k → Site k} {Y : Reg} {T T' : ℕ} (h : TreeOk S N T l ld b)
    (hr : Y.role = .lead) (hl : Y.lab = l) (hR : Res S S' l ld b T' σ Y) (hb : goTo S b Y.mv = b') :
    Resting S' ld b' := by
  intro i hi
  unfold Mate mate at hi
  simp only [Bool.and_eq_true, beq_iff_eq] at hi
  have hll : (S'.reg ld).lab = l := by rw [hR.lead.1]; exact hl
  have hne : i ≠ ld := by
    intro g; have := hi.1.1; rw [g, hR.lead.1] at this; exact absurd (hr.symm.trans this) (by decide)
  obtain ⟨g1, g2, g3, g4⟩ := hR.mates i hne hi.1.1 (hi.1.2.trans hll)
  obtain ⟨-, g5, g6⟩ := h.cast.free i hne g1 g2
  rw [g3]; exact ⟨g4.trans hb, g5, g6⟩

/-- **`LeadInv` after a slot**, from the correspondence of the sites and the part for the new mode. -/
theorem leadInv_res {j T' : ℕ} {σ : Site k → Site k} {Y : Reg} {r w₁ : Site k} {τ : Kids (Site k)}
    (hG : S'.G = S.G) (hR : Res S S' l ld b T' σ Y)
    (hT : TreeInv S l none ((S.reg ld).ev = .meet) r τ) (hlen : τ.sites.length = (S.reg ld).t)
    (hs : crew S l = (S.reg ld).s) (hF : ∀ u, Foreign S l u → Foreign S' l u)
    (hl : Y.lab = l) (hp : Y.probe = 0) (hc : Y.claim = 0) (ht : Y.t = (S.reg ld).t)
    (hs' : Y.s = (S.reg ld).s) (hev : Y.ev = .meet ↔ (S.reg ld).ev = .meet) (hE : EventOk N Y)
    (hw : OwnSite S l w₁) (hwp : sitePos S w₁ = some b') (hb : goTo S b Y.mv = b')
    (hmode : ModeInv S' j ld b' (σ w₁) (σ r) (kmap σ τ)) : LeadInv S' N j ld := by
  have e1 : (S'.reg ld).lab = l := by rw [hR.lead.1]; exact hl
  have e2 : (S'.reg ld).probe = 0 := by rw [hR.lead.1]; exact hp
  have e3 : (S'.reg ld).claim = 0 := by rw [hR.lead.1]; exact hc
  have e4 : (S'.reg ld).t = (S.reg ld).t := by rw [hR.lead.1]; exact ht
  have e5 : (S'.reg ld).s = (S.reg ld).s := by rw [hR.lead.1]; exact hs'
  have e6 : ((S'.reg ld).ev = .meet) = ((S.reg ld).ev = .meet) := by
    rw [hR.lead.1]; exact propext hev
  have e7 : EventOk N (S'.reg ld) := by rw [hR.lead.1]; exact hE
  unfold LeadInv
  dsimp only
  refine ⟨b', σ w₁, σ r, kmap σ τ, ?_, ?_, ?_, ?_, ?_, ?_, e7, ?_⟩
  · rw [e1]; exact (hR.moved.own w₁ hw).1
  · exact (hR.moved.own w₁ hw).2.2.trans hwp
  · rw [ite_eq_right (by rw [e2, e3]; decide)]
    exact hR.lead.2.trans hb
  · rw [ite_eq_right (by rw [e3]; simp), e1, e6]
    exact treeInv_moved hG hR.moved (fun _ => hF) hT
  · rw [ite_eq_right (by rw [e3]; simp), e4, sites_kmap, List.length_map, hlen]; rfl
  · rw [ite_eq_right (by rw [e3]; simp), e5, e1]
    exact (crew_congr hR.same).trans hs
  · unfold ModeInv at hmode
    exact hmode

/-- What the slot of a tree gives.  `next` needs that nodes of other trees stay nodes of other trees,
which depends on those trees. -/
structure TreeNext (S S' : Snap n D k) (N j : ℕ) (ld : Fin k) : Prop where
  sites : ∃ σ, Moved S S' (S.reg ld).lab σ
  same : ∀ i, (S'.role i ≠ .neu ∧ (S'.reg i).lab = (S.reg ld).lab) ↔
    (S.role i ≠ .neu ∧ (S.reg i).lab = (S.reg ld).lab)
  still : ∀ i, S'.role i ≠ .neu → (S'.reg i).lab = (S.reg ld).lab → (S'.reg i).transit = false ∧
    (S'.reg i).mv = none ∧ (S'.reg i).cmd = .no ∧ (S'.reg i).got = false
  home : ∀ i, S'.role i = .stl → (S'.reg i).lab = (S.reg ld).lab →
    ((S'.reg i).here = 1 ∧ (S'.reg i).plen ≤ 3 ∧ (S'.reg i).trip = if (S'.reg i).two then 2 else 0) ∧
    ((S'.reg i).two = true → ∃ T, S'.reg i = { S.reg i with T := T } ∧ S'.pos i = S.pos i)
  next : (∀ u, Foreign S (S.reg ld).lab u → Foreign S' (S.reg ld).lab u) →
    (S'.role ld = .lead ∧ LeadInv S' N j ld ∧ ((S'.reg ld).claim = 0 → (S'.reg ld).ok = 0)) ∨
    (S'.role ld = .stl ∧
      (∀ i, S'.role i ≠ .neu → (S'.reg i).lab = (S.reg ld).lab →
        S'.role i = .stl ∧ (S'.reg i).two = false) ∧
      ∃ r τ, TreeInv S' (S.reg ld).lab none False r τ)

theorem next_of_res {j T T' : ℕ} {σ : Site k → Site k} {Y : Reg} (h : TreeOk S N T (S.reg ld).lab ld b)
    (hR : Res S S' (S.reg ld).lab ld b T' σ Y) (hr : Y.role = .lead) (ht : Y.transit = false)
    (hok : Y.ok = 0) (hL : ∀ i, S'.role i = .lead → S.role i = .lead) (hn : (∀ u, Foreign S (S.reg ld).lab u → Foreign S' (S.reg ld).lab u) →
      LeadInv S' N j ld) : TreeNext S S' N j ld := by
  have hld : S'.role ld = .lead := by unfold Snap.role; rw [hR.lead.1]; exact hr
  refine ⟨⟨σ, hR.moved⟩, hR.same, fun i h1 h2 => ?_, fun i h1 h2 => ?_, fun hF =>
    Or.inl ⟨hld, hn hF, fun _ => by rw [hR.lead.1]; exact hok⟩⟩
  · by_cases h3 : i = ld
    · rw [h3, hR.lead.1]; exact ⟨ht, rfl, rfl, rfl⟩
    · cases h4 : S'.role i with
      | neu => exact absurd h4 h1
      | stl => exact (hR.home i h4 h2).2.1
      | free =>
        obtain ⟨g1, g2, g3, -⟩ := hR.mates i h3 h4 h2
        have h6 := h.rest i (by rw [g1]; decide)
        have h7 := h.rest2 i (by rw [g1]; decide)
        rw [g3]; exact ⟨h6.2.2.1, h7.1, h6.2.2.2.2, h7.2⟩
      | lead =>
        exact absurd (h.only i (hL i h4) ((hR.same i).1 ⟨h1, h2⟩).2) h3
  · obtain ⟨g1, -, g3⟩ := hR.home i h1 h2
    exact ⟨g1, fun g => ⟨T', g3 g⟩⟩

/-! ## Counting -/

theorem crew_ge {door : Prop} {r : Site k} {τ : Kids (Site k)} (hT : TreeInv S l none door r τ)
    (h : ∀ x, OwnSite S l x → x.2 = false) (hl : S.role ld = .lead) (hll : (S.reg ld).lab = l) :
    τ.sites.length + 1 ≤ crew S l := by
  classical
  have hn : (τ.sites.map Prod.fst).Nodup := List.Nodup.map_on (fun x hx y hy hxy =>
    Prod.ext hxy ((h x ((hT.all x).1 hx)).trans (h y ((hT.all y).1 hy)).symm)) hT.nodup
  have h1 : ld ∉ (τ.sites.map Prod.fst).toFinset := by
    intro g
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 g)
    have := ((hT.all x).1 hx).1.1
    rw [hl] at this; cases this
  have h2 : (insert ld (τ.sites.map Prod.fst).toFinset).card = τ.sites.length + 1 := by
    rw [Finset.card_insert_of_notMem h1, List.toFinset_card_of_nodup hn, List.length_map]
  rw [← h2]
  unfold crew
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases Finset.mem_insert.1 hi with rfl | hi
  · exact ⟨by rw [hl]; decide, hll⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hi)
    have := (hT.all x).1 hx
    exact ⟨by rw [this.1.1]; decide, this.2⟩

theorem crew_le {door : Prop} {r : Site k} {τ : Kids (Site k)} (hT : TreeInv S l none door r τ)
    (ho : ∀ i, S.role i = .lead → (S.reg i).lab = l → i = ld)
    (hf : ∀ i, S.role i = .free → (S.reg i).lab ≠ l) (Z : Finset (Fin k))
    (hZ : ∀ i ∈ Z, OwnSite S l (i, true)) : crew S l + Z.card ≤ τ.sites.length + 1 := by
  classical
  have key : ((Finset.univ.filter fun i => S.role i ≠ .neu ∧ (S.reg i).lab = l).erase ld).image
      (fun i => ((i, false) : Site k)) ∪ Z.image (fun i => ((i, true) : Site k)) ⊆ τ.sites.toFinset := by
    intro x hx
    rw [List.mem_toFinset, hT.all]
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨⟨?_, fun g => by cases g⟩, hi.2.2⟩
      cases h : S.role i with
      | neu => exact absurd h hi.2.1
      | stl => rfl
      | free => exact absurd hi.2.2 (hf i h)
      | lead => exact absurd (ho i h hi.2.2) hi.1
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      exact hZ i hi
  have h1 := Finset.card_le_card key
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
    Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)] at h1
  · have h2 := Finset.pred_card_le_card_erase
      (s := Finset.univ.filter fun i => S.role i ≠ .neu ∧ (S.reg i).lab = l) (a := ld)
    have h3 := List.toFinset_card_le τ.sites
    unfold crew
    omega
  · rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨m, -, h⟩ := Finset.mem_image.1 hy
    cases h

theorem covered_zero {σ : Site k → Site k} {τ : Kids (Site k)} (h : ∀ x ∈ τ.sites, (σ x).2 = false) :
    covered (kmap σ τ) = 0 := by
  unfold covered
  rw [sites_kmap, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  rw [h x hx]; decide

theorem kmap_id {α : Type} (F : Kids α) : kmap id F = F := by
  induction F with
  | nil => rfl
  | node x a b iha ihb => simp [kmap, iha, ihb]
end

/-! ## The history of a slot -/

section
variable {sn : ℕ → Snap n D k} {N T₀ : ℕ} {ld : Fin k} {b : Fin n}

theorem slot_hist (hsn : SlotRun sn N T₀) : ∀ r ≤ 8, ∀ i, ((sn r).reg i).id = ((sn 0).reg i).id ∧
    ((sn r).role i = .lead → (sn 0).role i = .lead) ∧
    ((sn 0).role i ≠ .neu → (sn r).role i ≠ .neu ∧ ((sn r).reg i).lab = ((sn 0).reg i).lab) ∧
    ((sn 0).role i = .neu → ((sn r).reg i = (sn 0).reg i ∧ (sn r).pos i = (sn 0).pos i) ∨
      ((sn r).role i ≠ .neu ∧ ∃ m, (sn 0).role m = .lead ∧
        ((sn r).reg i).lab = ((sn 0).reg m).lab)) := by
  intro r
  induction r with
  | zero => exact fun _ i => ⟨rfl, id, fun h => ⟨h, rfl⟩, fun _ => Or.inl ⟨rfl, rfl⟩⟩
  | succ r ih =>
    intro hr i
    have a1 := hsn.lo
    have a2 := hsn.hi
    have ih := ih (by omega)
    obtain ⟨-, g2, g3, g4, g5⟩ := round_good (hsn.round r (by omega)) (hsn.goods r (by omega))
      (by omega) (by omega) i
    obtain ⟨i1, i2, i3, i4⟩ := ih i
    refine ⟨g2.trans i1, fun h => i2 (g3 h), fun h => ?_, fun h => ?_⟩
    · obtain ⟨j1, j2⟩ := i3 h
      exact ⟨(g4 j1).1, (g4 j1).2.trans j2⟩
    · rcases i4 h with ⟨j1, j2⟩ | ⟨j1, m, j2, j3⟩
      · have h' : (sn r).role i = .neu := by unfold Snap.role at h ⊢; rw [j1]; exact h
        rcases g5 h' with ⟨q1, q2⟩ | ⟨m, q1, -, -, -, q2⟩
        · exact Or.inl ⟨q1.trans j1, q2.trans j2⟩
        · right
          have q3 := (ih m).2.1 q1
          refine ⟨by unfold Snap.role; rw [q2]; exact (by decide : Role.stl ≠ Role.neu), m, q3, ?_⟩
          rw [q2]; exact ((ih m).2.2.1 (by rw [q3]; decide)).2
      · exact Or.inr ⟨(g4 j1).1, m, j2, (g4 j1).2.trans j3⟩

/-! ## RET: one step to the parent -/

theorem visitRes_ok (Z c : Reg) : (visitRes Z c).ok = Z.ok := by
  unfold visitRes tourStep
  by_cases h : c.here = 2
  · simp only [h, ite_true]
    split <;> rename_i heq
    · split at heq
      · cases heq; rfl
      · split at heq
        · cases heq
        · cases heq; rfl
    · split <;> rfl
  · simp only [h, ite_false]
    split <;> rename_i heq
    · split at heq
      · cases heq; rfl
      · split at heq
        · cases heq
        · cases heq; rfl
    · split <;> rfl

theorem unStart_ok (Z : Reg) : (unStart Z).ok = Z.ok := by unfold unStart; split <;> rfl

/-- **RET below the root**: the leader and its team go to the parent. -/
theorem ret_next {j : ℕ} (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ ((sn 0).reg ld).lab ld b)
    (hcar : ((sn 0).reg ld).carry = true) (hok : ((sn 0).reg ld).ok = 0)
    (hI : LeadInv (sn 0) N j ld) (hm : ((sn 0).reg ld).mode = .ret) (hd : ((sn 0).reg ld).dep ≠ 0) :
    TreeNext (sn 0) (sn 8) N (j + 1) ld := by
  obtain ⟨hp, hc, -⟩ := leadInv_zero hI (Or.inl hm)
  obtain ⟨b', w, r, τ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := leadInv_data hI hp hc
  obtain rfl : b' = b := h3.symm.trans h.pos
  unfold ModeInv at h8
  rw [hm] at h8
  obtain ⟨-, -, -, m1, m2, v, m3, rfl, m4⟩ := h8
  obtain ⟨w', t1, t2, p, u, v', t3, t4, t5, t6⟩ := tour_parent h4 m3 (by rw [← m4]; exact hd)
  have hR := ret_slot hsn h hcar (h.rest2 ld (by rw [h.lead]; decide)).2 hp hc hm hd h1 h2
  obtain rfl : u = b' := Option.some.inj (t4.symm.trans h2)
  have hgo : goTo (sn 0) u (siteRec (sn 0) v.site).par = v' := by rw [t3]; exact goTo_hop t6
  have hrest := (h.rest ld (by rw [h.lead]; decide)).2.2.1
  refine next_of_res h hR h.lead hrest hok (fun i => (slot_hist hsn 8 le_rfl i).2.1) fun hF => ?_
  refine leadInv_res (w₁ := w'.site) (hsn.graph 8 le_rfl) hR h4 h5 h6 hF rfl hp hc rfl rfl Iff.rfl h7
    (tour_own h4 t1).1 t5 hgo ?_
  have hrs := res_resting (b' := v') h (by exact h.lead) (by rfl) hR hgo
  unfold ModeInv
  have hmode : ((sn 8).reg ld).mode = .ret := by rw [hR.lead.1]; exact hm
  rw [hmode]
  refine ⟨hrs, by rw [hR.lead.1]; exact hp, by rw [hR.lead.1]; exact hc, by rw [hR.lead.1]; exact m1, ?_, w', ?_,
    rfl, ?_⟩
  · rw [kmap_id, hR.lead.1]; exact m2
  · rw [kmap_id]; exact t1
  · rw [hR.lead.1]
    change newDep _ = _
    unfold newDep
    simp only [t3, Option.isNone_some, Bool.false_eq_true, ite_false]
    change ((sn 0).reg ld).dep - 1 = _
    omega

/-! ## UNCOVER: one step of the tour -/

/-- The leader settles at the last second home: all robots of the tree are then settled. -/
theorem settled_next {j : ℕ} {i₀ : Fin k} {r : Site k} {τ : Kids (Site k)} (hsn : SlotRun sn N T₀)
    (h : TreeOk (sn 0) N T₀ ((sn 0).reg ld).lab ld b)
    (hT : TreeInv (sn 0) ((sn 0).reg ld).lab none (((sn 0).reg ld).ev = .meet) r τ)
    (hlen : τ.sites.length = ((sn 0).reg ld).t) (hs : crew (sn 0) ((sn 0).reg ld).lab = ((sn 0).reg ld).s)
    (hE : EventOk N ((sn 0).reg ld))
    (hS : Settled (sn 0) (sn 8) ((sn 0).reg ld).lab N ld i₀ b (T₀ + 8)) :
    TreeNext (sn 0) (sn 8) N (j + 1) ld := by
  generalize hl : ((sn 0).reg ld).lab = l at *
  have c1 := crew_le hT h.only hS.nofree {i₀} (by simpa using hS.own)
  rw [Finset.card_singleton, hs, hlen] at c1
  have hev : ((sn 0).reg ld).ev = .full := by
    unfold EventOk at hE
    split at hE
    · assumption
    all_goals exact absurd hE.1 (by omega)
  have hts : ((sn 0).reg ld).t = ((sn 0).reg ld).s := by unfold EventOk at hE; rw [hev] at hE; exact hE
  have honly : ∀ i, OwnSite (sn 0) l (i, true) → i = i₀ := by
    intro i hi
    by_contra g
    have c2 := crew_le hT h.only hS.nofree {i, i₀} (by
      intro m hm; rcases Finset.mem_insert.1 hm with rfl | hm
      · exact hi
      · rw [Finset.mem_singleton.1 hm]; exact hS.own)
    rw [Finset.card_pair g, hs, hlen] at c2
    omega
  have hild : i₀ ≠ ld := by
    intro g; have := hS.own.1.1; dsimp only at this; rw [g, h.lead] at this; cases this
  have hi2 : ((sn 0).reg i₀).two = true := hS.own.1.2 rfl
  have e0 : (sn 8).reg i₀ = { single ((sn 0).reg i₀) with T := T₀ + 8 } ∧ (sn 8).pos i₀ = (sn 0).pos i₀ := by
    obtain ⟨g1, g2⟩ := hS.stl i₀ hild hS.own.1.1 hS.own.2
    refine ⟨?_, g2⟩
    rw [g1]
    unfold hitReg endReg
    rw [ite_eq_left rfl, ite_eq_left ⟨hS.own.1.1, hi2, rfl⟩]
    rfl
  have e1 : ∀ i, i ≠ ld → i ≠ i₀ → (sn 0).role i = .stl → ((sn 0).reg i).lab = l →
      (sn 8).reg i = { (sn 0).reg i with T := T₀ + 8 } ∧ (sn 8).pos i = (sn 0).pos i ∧
        ((sn 0).reg i).two = false := by
    intro i g1 g2 g3 g4
    obtain ⟨g5, g6⟩ := hS.stl i g1 g3 g4
    have g7 : ((sn 0).reg i).two = false := by
      by_contra g
      exact g2 (honly i ⟨⟨g3, fun _ => by simpa using g⟩, g4⟩)
    refine ⟨?_, g6, g7⟩
    rw [g5]
    have g8 : hitReg l N (sn 0).reg i₀ none i = (sn 0).reg i := by
      unfold hitReg
      rw [ite_eq_right g2, ite_eq_right (fun g : some i = none => by cases g)]
    rw [g8, endReg_plain (h.home i g3).2.2]
  have hM : Moved (sn 0) (sn 8) l (swap i₀ ld) := by
    refine moved_swap (hsn.graph 8 le_rfl) hS.own.1.1 hS.own.2 hi2 hS.at' (by rw [h.lead]; decide)
      e0.1 e0.2 hS.lead.1 hS.lead.2 fun i g1 g2 g3 => ?_
    have g4 : (sn 0).role i = .stl ∧ ((sn 0).reg i).lab = l := by
      rcases g3 with g3 | g3
      · exact g3
      · exact (hS.back i g2 (by rw [g3.1]; decide) g3.2).symm
    obtain ⟨g5, g6, -⟩ := e1 i g2 g1 g4.1 g4.2
    exact ⟨_, g5, g6⟩
  have hall : ∀ i, (sn 8).role i ≠ .neu → ((sn 8).reg i).lab = l → (sn 8).role i = .stl ∧
      ((sn 8).reg i).two = false ∧ ((sn 8).reg i).here = 1 ∧ ((sn 8).reg i).plen ≤ 3 ∧
      ((sn 8).reg i).trip = 0 ∧ ((sn 8).reg i).transit = false ∧ ((sn 8).reg i).mv = none ∧
      ((sn 8).reg i).cmd = .no ∧ ((sn 8).reg i).got = false := by
    intro i g1 g2
    by_cases g3 : i = ld
    · subst g3; unfold Snap.role; rw [hS.lead.1]; simp [stlReg]
    · obtain ⟨g4, g5⟩ := hS.back i g3 g1 g2
      have g6 := h.rest i (by rw [g5]; decide)
      have g7 := h.rest2 i (by rw [g5]; decide)
      have g8 := h.home i g5
      by_cases g9 : i = i₀
      · subst g9; unfold Snap.role at g5 ⊢; rw [e0.1]
        exact ⟨g5, rfl, rfl, Nat.zero_le _, rfl, g6.2.2.1, g7.1, g6.2.2.2.2, g7.2⟩
      · obtain ⟨q1, -, q3⟩ := e1 i g3 g9 g5 g4
        unfold Snap.role at g5 ⊢; rw [q1]
        exact ⟨g5, q3, g8.1, g8.2.1, by rw [q3] at g8; exact g8.2.2, g6.2.2.1, g7.1, g6.2.2.2.2, g7.2⟩
  have hne : (((sn 0).reg ld).ev = .meet) = False := by rw [hev]; simp
  rw [hne] at hT
  refine ⟨⟨_, by rw [hl]; exact hM⟩, fun i => ?_, fun i g1 g2 => ?_, fun i g1 g2 => ?_, fun _ => Or.inr ⟨?_, ?_, ?_⟩⟩
  · rw [hl]
    constructor
    · rintro ⟨g1, g2⟩
      by_cases g3 : i = ld
      · subst g3; exact ⟨by rw [h.lead]; decide, hl⟩
      · obtain ⟨g4, g5⟩ := hS.back i g3 g1 g2; exact ⟨by rw [g5]; decide, g4⟩
    · rintro ⟨g1, g2⟩
      obtain ⟨g3, g4⟩ := (slot_hist hsn 8 le_rfl i).2.2.1 g1
      exact ⟨g3, g4.trans g2⟩
  · obtain ⟨-, -, -, -, -, q⟩ := hall i g1 (g2.trans hl); exact q
  · obtain ⟨-, q1, q2, q3, q4, -⟩ := hall i (by rw [g1]; decide) (g2.trans hl)
    exact ⟨⟨q2, q3, by rw [q1]; exact q4⟩, fun g => by rw [q1] at g; cases g⟩
  · unfold Snap.role; rw [hS.lead.1]; rfl
  · intro i g1 g2; obtain ⟨q1, q2, -⟩ := hall i g1 (g2.trans hl); exact ⟨q1, q2⟩
  · rw [hl]; exact ⟨_, _, treeInv_moved (hsn.graph 8 le_rfl) hM (fun g => g.elim) hT⟩

theorem atVisit_vmap {S S' : Snap n D k} {l : ℕ} {σ : Site k → Site k} (hM : Moved S S' l σ)
    {L : Reg} {v : Visit (Site k)} (h1 : OwnSite S l v.site) (h2 : ∀ c, v.came = some c → OwnSite S l c)
    (h : AtVisit S L v) : AtVisit S' L (vmap σ v) := by
  refine ⟨h.1, h.2.1.trans ?_, fun g => (h.2.2 ?_).trans (nxt_vmap hM h1 h2).symm⟩
  · unfold vmap; cases v.came <;> rfl
  · intro g'; apply g; unfold vmap; rw [g']; rfl

/-- **UNCOVER**, and RET at the root, where the tour begins. -/
theorem unc_next {j : ℕ} (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ ((sn 0).reg ld).lab ld b)
    (hcar : ((sn 0).reg ld).carry = true) (hok : ((sn 0).reg ld).ok = 0)
    (hI : LeadInv (sn 0) N j ld)
    (hm : ((sn 0).reg ld).mode = .uncover ∨
      (((sn 0).reg ld).mode = .ret ∧ ((sn 0).reg ld).dep = 0)) :
    TreeNext (sn 0) (sn 8) N (j + 1) ld := by
  obtain ⟨hp, hc, -⟩ := leadInv_zero hI (hm.elim (fun g => Or.inr (Or.inl g)) fun g => Or.inl g.1)
  obtain ⟨b', w, r, τ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := leadInv_data hI hp hc
  obtain rfl : b' = b := h3.symm.trans h.pos
  obtain ⟨hmv, hgot⟩ := h.rest2 ld (by rw [h.lead]; decide)
  have hrest := h.rest ld (by rw [h.lead]; decide)
  have hus := unStart_spec ((sn 0).reg ld) hm hgot hmv
  -- the entry of the tour at which the leader is
  have hv : ((sn 0).reg ld).ev ≠ .no ∧ ∃ pre v post, τ.tour = pre ++ v :: post ∧ v.site = w ∧
      AtVisit (sn 0) (unStart ((sn 0).reg ld)) v ∧ ∀ z ∈ pre, z.site.2 = false := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, z15, z16⟩ := hus
    unfold ModeInv at h8
    rcases hm with hm | ⟨hm, hd⟩
    · rw [hm] at h8
      obtain ⟨-, -, -, m1, pre, v, post, m2, m3, m4, m5⟩ := h8
      refine ⟨m1, pre, v, post, m2, m3, ?_, m5⟩
      rcases z16 with ⟨q1, q2, -⟩ | ⟨-, -, q⟩
      · exact ⟨z15.trans m4.1, q1.trans m4.2.1, fun g => q2.trans (m4.2.2 g)⟩
      · rw [hm] at q; cases q
    · rw [hm] at h8
      obtain ⟨-, -, -, m1, -, v, m3, m4, m5⟩ := h8
      have hwr : w = r := m4.symm.trans (tour_root h4 m3 (m5.symm.trans hd))
      obtain ⟨a, ha, -⟩ := h4.shape
      refine ⟨m1, [], ⟨r, 0, none⟩, Kids.walk r 0 a, by rw [ha]; rfl, hwr.symm, ?_, fun z hz => by cases hz⟩
      rcases z16 with ⟨-, -, q⟩ | ⟨q1, -, -⟩
      · rw [hm] at q; cases q
      · exact ⟨z15.trans hd, q1, fun g => absurd rfl g⟩
  obtain ⟨hne, pre, v, post, t1, t2, t3, t4⟩ := hv
  rcases unc_slot hsn h hcar hgot hmv hp hc hm h1 h2 with ⟨σ, c, u1, hR, u2, u3⟩ | ⟨i₀, hS⟩
  swap
  · exact settled_next hsn h h4 h5 h6 h7 hS
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, -⟩ := hus
  have hYok : (visitRes (unStart ((sn 0).reg ld)) c).ok = 0 := by rw [visitRes_ok, unStart_ok, hok]
  have hYtr : (visitRes (unStart ((sn 0).reg ld)) c).transit = false := by
    have e1 : ∀ Z c, (visitRes Z c).transit = Z.transit := by
      intro Z c
      unfold visitRes tourStep
      by_cases h : c.here = 2
      · simp only [h, ite_true]
        split <;> rename_i heq
        · split at heq
          · cases heq; rfl
          · split at heq
            · cases heq
            · cases heq; rfl
        · split <;> rfl
      · simp only [h, ite_false]
        split <;> rename_i heq
        · split at heq
          · cases heq; rfl
          · split at heq
            · cases heq
            · cases heq; rfl
        · split <;> rfl
    rw [e1]; unfold unStart; split <;> exact hrest.2.2.1
  obtain ⟨⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11⟩, hcase⟩ :=
    visit_spec (unStart ((sn 0).reg ld)) c z1 z2
  rw [u1] at hcase
  have hG := hsn.graph 8 le_rfl
  have hYl := y5.trans z7
  have hYr : (visitRes (unStart ((sn 0).reg ld)) c).role = .lead := y1.trans (z3.trans h.lead)
  refine next_of_res h hR hYr hYtr hYok (fun i => (slot_hist hsn 8 le_rfl i).2.1) fun hF => ?_
  generalize hYY : visitRes (unStart ((sn 0).reg ld)) c = Y at *
  generalize hZZ : unStart ((sn 0).reg ld) = Z at *
  have hYp := y3.trans (z5.trans hp)
  have hYc := y4.trans (z6.trans hc)
  have hYs := y9.trans z11
  have hYt := y10.trans z12
  -- the leader reads the next port of the tour
  have hq : nextQ Z (siteRec (sn 0) w) = nxt (sn 0) v := by
    unfold nextQ
    obtain ⟨-, q2, q3⟩ := t3
    unfold nxt at q3 ⊢
    cases hca : v.came with
    | none => rw [q2, hca, ← t2]; rfl
    | some x => rw [q2, hca, ite_eq_right (by simp), q3 (by rw [hca]; simp), hca]
  rw [hq] at hcase
  have hvt : v ∈ τ.tour := by rw [t1]; simp
  have hpre : ∀ z ∈ pre ++ [v], (σ z.site).2 = false := by
    intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · have := t4 z hz; rw [u3 _ this]; exact this
    · rw [List.mem_singleton.1 hz, t2]; exact u2
  have hEv : Y.ev = Z.ev → (Y.ev = .meet ↔ ((sn 0).reg ld).ev = .meet) := fun g => by rw [g, z14]
  have hEE : Y.ev = Z.ev → EventOk N Y := by
    intro g; unfold EventOk at h7 ⊢; rw [g, z14, hYs, hYt]; exact h7
  have hnx := tour_next h4 t1
  -- one more step of the tour
  have hgoon : ∀ w' post' v', post = w' :: post' → sitePos (sn 0) w'.site = some v' →
      goTo (sn 0) b' Y.mv = v' → Y.mode = .uncover → Y.ev = Z.ev → AtVisit (sn 0) (endLead Y) w' →
      LeadInv (sn 8) N (j + 1) ld := by
    intro w' post' v' q1 q2 q3 q4 q5 q6
    have hw' : w' ∈ τ.tour := by rw [t1, q1]; simp
    obtain ⟨o1, o2⟩ := tour_own h4 hw'
    refine leadInv_res (w₁ := w'.site) hG hR h4 h5 h6 hF hYl hYp hYc hYt hYs (hEv q5) (hEE q5) o1 q2 q3 ?_
    have hrs := res_resting (b' := v') h hYr hYl hR q3
    have hmode : ((sn 8).reg ld).mode = .uncover := by rw [hR.lead.1]; exact q4
    unfold ModeInv
    rw [hmode]
    refine ⟨hrs, by rw [hR.lead.1]; exact hYp, by rw [hR.lead.1]; exact hYc, ?_, (pre ++ [v]).map (vmap σ),
      vmap σ w', post'.map (vmap σ), ?_, rfl, ?_, ?_⟩
    · rw [hR.lead.1]; change Y.ev ≠ .no; rw [q5, z14]; exact hne
    · rw [tour_kmap, t1, q1]; simp
    · have := atVisit_vmap hR.moved o1 o2 q6
      rw [hR.lead.1]; exact this
    · intro z hz
      obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hz
      exact hpre z' hz'
  rcases hcase with ⟨p, q1, q2, q3, q4, q5, q6⟩ | ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ | ⟨q1, q2, q3, q4, q5⟩
  · rcases hnx with ⟨-, g, -⟩ | ⟨w', post', g1, g⟩
    · rw [q1] at g; cases g
    rcases g with ⟨p', x, u, g2, g3, g4, g5, g6, g7⟩ | ⟨g, -⟩
    swap
    · rw [q1] at g; cases g
    rw [q1] at g2; cases g2
    rw [t2, h2] at g5; cases g5
    refine hgoon w' post' u g1 g7 (by rw [q4]; exact goTo_hop g6) q2 q3
      ⟨?_, ?_, fun g => absurd g3 g⟩
    · change newDep Y = _; rw [q5, g4, t3.1]
    · rw [g3]; exact q6
  · rcases hnx with ⟨-, -, g⟩ | ⟨w', post', g1, g⟩
    · exact absurd (t3.1.trans g) q2
    rcases g with ⟨p', x, u, g2, -⟩ | ⟨-, g2, g3, p, u, v', g4, g5, g6, g7⟩
    · rw [q1] at g2; cases g2
    rw [t2] at g4 g5
    rw [h2] at g5; cases g5
    refine hgoon w' post' v' g1 g6 (by rw [q5, g4]; exact goTo_hop g7) q3 q4 ⟨?_, ?_, fun _ => ?_⟩
    · change newDep Y = _
      rw [q6 (by rw [q5, g4]; simp), t3.1, g2]; rfl
    · rw [g3]; exact q7
    · unfold nxt; rw [g3, t2]; exact q8
  · -- the end of the tour
    have hpost : post = [] := by
      rcases hnx with ⟨g, -⟩ | ⟨w', post', g1, g⟩
      · exact g
      rcases g with ⟨p', x, u, g2, -⟩ | ⟨-, g2, -⟩
      · rw [q1] at g2; cases g2
      · have := t3.1; omega
    have hwr : v.site = r := tour_root h4 hvt (t3.1.symm.trans q2)
    have hall : ∀ x, OwnSite (sn 0) ((sn 0).reg ld).lab x → (σ x).2 = false := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := tour_all h4 hx
      rw [t1, hpost] at hz
      exact hpre z hz
    have hcov : covered (kmap σ τ) = 0 := covered_zero fun x hx => hall x ((h4.all x).1 hx)
    have hgo : goTo (sn 0) b' Y.mv = b' := by rw [q3]; rfl
    have hrs := res_resting (b' := b') h hYr hYl hR hgo
    have hT8 : Y.ev = Z.ev → ((sn 0).reg ld).ev ≠ .full := by
      intro g1 g
      have hl8 : (sn 8).role ld = .lead := by unfold Snap.role; rw [hR.lead.1]; exact hYr
      have hll8 : ((sn 8).reg ld).lab = ((sn 0).reg ld).lab := by rw [hR.lead.1]; exact hYl
      have c1 := crew_ge (treeInv_moved hG hR.moved (fun _ => hF) h4) (fun y hy => by
        obtain ⟨x, hx, rfl⟩ := hR.moved.onto y hy; exact hall x hx) hl8 hll8
      rw [sites_kmap, List.length_map, crew_congr hR.same, h5, h6] at c1
      unfold EventOk at h7; rw [g] at h7
      dsimp only at h7
      omega
    rcases q5 with ⟨e1, e2, e3, e4, e5, e6⟩ | ⟨e1, e2, e3⟩
    · have e1' : ((sn 0).reg ld).ev = .quota := z14.symm.trans e1
      refine leadInv_res (w₁ := w) hG hR h4 h5 h6 hF hYl hYp hYc hYt hYs (by rw [e3, e1']; decide) ?_ h1 h2 hgo ?_
      · unfold EventOk at h7 ⊢; rw [e1'] at h7; rw [e3, hYs, hYt]; exact h7
      have hmode : ((sn 8).reg ld).mode = .cover := by rw [hR.lead.1]; exact e2
      have hwait : ((sn 8).reg ld).wait = false := by rw [hR.lead.1]; exact e6
      have hpend : ((sn 8).reg ld).pend = false := by rw [hR.lead.1]; exact e5
      have hdep : ((sn 8).reg ld).dep = 0 := by rw [hR.lead.1]; exact q4
      unfold ModeInv
      rw [hmode]
      obtain ⟨a, ha, -⟩ := h4.shape
      refine ⟨hrs, by rw [hR.lead.1]; exact hYp, by rw [hR.lead.1]; exact hYc,
        by rw [hR.lead.1]; exact e3, [], ⟨σ r, 0, none⟩, Kids.walk (σ r) 0 (kmap σ a), ?_, ?_, hdep, ?_⟩
      · rw [ha]; rfl
      · rw [← t2, hwr]
      · dsimp only
        rw [hwait, hpend, hcov]
        refine ⟨fun x hx => by simp [pairs] at hx, by simp [pairs], by simp, fun _ => ⟨hdep, ?_, fun g => absurd rfl g⟩,
          fun g => by simp at g, fun g => by simp at g⟩
        rw [hR.lead.1]; exact e4
    · refine leadInv_res (w₁ := w) hG hR h4 h5 h6 hF hYl hYp hYc hYt hYs (hEv e3) (hEE e3) h1 h2 hgo ?_
      have hmode : ((sn 8).reg ld).mode = .idle := by rw [hR.lead.1]; exact e2
      have hev8 : ((sn 8).reg ld).ev = ((sn 0).reg ld).ev := by rw [hR.lead.1]; exact e3.trans z14
      unfold ModeInv
      rw [hmode]
      refine ⟨by rw [← t2, hwr], hrs, hcov, by rw [hR.lead.1]; exact q4, by rw [hR.lead.1]; exact hYp,
        by rw [hR.lead.1]; exact hYc, Or.inr ⟨by omega, ?_⟩⟩
      rw [hev8]
      have g1 := hT8 e3
      rw [z14] at e1
      revert hne g1 e1
      cases ((sn 0).reg ld).ev <;> simp

/-- **A leader that has stopped** waits. -/
theorem idle_next {j : ℕ} (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ ((sn 0).reg ld).lab ld b)
    (hcar : ((sn 0).reg ld).carry = true) (hok : ((sn 0).reg ld).ok = 0) (hT : T₀ ≠ G0 N) (hj : 0 < j)
    (hI : LeadInv (sn 0) N j ld) (hm : ((sn 0).reg ld).mode = .idle) :
    TreeNext (sn 0) (sn 8) N (j + 1) ld := by
  obtain ⟨hp, hc, -⟩ := leadInv_zero hI (Or.inr (Or.inr hm))
  obtain ⟨b', w, r, τ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := leadInv_data hI hp hc
  obtain rfl : b' = b := h3.symm.trans h.pos
  obtain ⟨hmv, hgot⟩ := h.rest2 ld (by rw [h.lead]; decide)
  have hrest := h.rest ld (by rw [h.lead]; decide)
  have hlo := hsn.lo
  have hW : ∀ r, Waits ((sn 0).reg ld) r := fun _ => ⟨h.lead, hcar, hp, hc, Or.inl hm⟩
  have hs1 := wait_step hsn (r := 0) (by omega) h.st h.cast (hW 0) hrest.1 (Or.inl hrest.2.2.2.2)
    (fun _ => hT) fun _ _ => Or.inl hm
  have h8' := slot_tail (r := 1) hsn h.cast h.ways (fun i _ => h.free_pos i) hrest.1 (Or.inr hm)
    (fun r _ => hW r) (Or.inl hrest.2.2.2.2) (by omega) 6 rfl hs1
  have hR := res_id (hsn.graph 8 le_rfl) h h.lead rfl h8'
  have hgo : goTo (sn 0) b' ((sn 0).reg ld).mv = b' := by rw [hmv]; rfl
  refine next_of_res h hR h.lead hrest.2.2.1 hok (fun i => (slot_hist hsn 8 le_rfl i).2.1) fun hF => ?_
  refine leadInv_res (w₁ := w) (hsn.graph 8 le_rfl) hR h4 h5 h6 hF rfl hp hc rfl rfl Iff.rfl h7 h1 h2 hgo ?_
  have hrs := res_resting (b' := b') h h.lead rfl hR hgo
  have hmode : ((sn 8).reg ld).mode = .idle := by rw [hR.lead.1]; exact hm
  unfold ModeInv at h8 ⊢
  rw [hm] at h8
  rw [hmode]
  obtain ⟨m1, -, m2, m3, -, -, m4⟩ := h8
  refine ⟨m1, hrs, by rw [kmap_id]; exact m2, ?_, by rw [hR.lead.1]; exact hp, by rw [hR.lead.1]; exact hc,
    Or.inr ⟨by omega, ?_⟩⟩
  · rw [hR.lead.1]
    change newDep _ = 0
    unfold newDep; rw [hmv]; exact m3
  · rw [hR.lead.1]
    rcases m4 with ⟨g, -⟩ | ⟨-, g⟩
    · omega
    · exact g
end


/-! ## A tree without a leader -/

section
variable {sn : ℕ → Snap n D k} {N T₀ l : ℕ}

/-- What the slot of a tree without a leader needs: no leader has its label, and its robots rest. -/
structure CalmOk (S : Snap n D k) (N T l : ℕ) : Prop where
  none' : ∀ i, S.role i = .lead → (S.reg i).lab ≠ l
  rest : ∀ i, S.role i ≠ .neu → (S.reg i).N = N ∧ (S.reg i).T = T ∧ (S.reg i).transit = false ∧
    (S.reg i).walk = false ∧ (S.reg i).cmd = .no
  home : ∀ i, S.role i = .stl → (S.reg i).here = 1 ∧ (S.reg i).plen ≤ 3 ∧
    (S.reg i).trip = if (S.reg i).two then 2 else 0
  paths : ∀ i, IsSite S (i, true) →
    ∃ u, sitePos S (i, true) = some u ∧ pathEnd S u (backs (S.reg i)) = some (S.pos i)
  calm : ∀ i, S.role i = .free → (S.reg i).lab = l → (S.reg i).probe ≠ 2 ∧ (S.reg i).claim = 0

theorem CalmOk.cast {S : Snap n D k} {T : ℕ} (h : CalmOk S N T l) :
    Cast N l (fun _ => False) S.reg := by
  refine ⟨fun i _ h2 h3 => ?_, fun i _ h2 h3 => ?_⟩
  · obtain ⟨h4, h5, h6, h7, h8⟩ := h.rest i (by unfold Snap.role; rw [h2]; decide)
    obtain ⟨h9, h10, h11⟩ := h.home i h2
    refine ⟨h2, h7, h9, h8, ?_, fun h12 => ?_, h4⟩
    · split
      · rfl
      · rename_i h12; rw [h11, ite_eq_right h12]
    · left; rw [h11, ite_eq_left h12]
  · exact ⟨(h.rest i (by unfold Snap.role; rw [h2]; decide)).2.2.1, h.calm i h2 h3⟩

theorem CalmOk.mid {S : Snap n D k} {T : ℕ} (h : CalmOk S N T l) :
    Mid S S l (fun _ => False) S.reg S.pos T 0 := by
  refine ⟨fun i _ h2 h3 => ⟨?_, ?_⟩, fun i _ h2 h3 => ⟨?_, rfl⟩, fun i _ h2 h3 => ⟨h3, ?_⟩⟩
  · have h4 := (h.rest i (by unfold Snap.role; rw [h2]; decide)).2.1
    have h5 := (h.home i h2).1
    unfold midReg hereAt
    generalize S.reg i = a at h4 h5
    cases a
    simp only at h4 h5
    subst h4; subst h5
    simp
  · unfold midPos; split <;> rfl
  · exact withT (h.rest i (by unfold Snap.role; rw [h2]; decide)).2.1
  · cases h4 : (S.reg i).role with
    | neu => exact absurd h4 h2
    | stl => exact Or.inl rfl
    | free => exact Or.inr rfl
    | lead => exact absurd h3 (h.none' i h4)

/-- **A tree without a leader does not change in a slot**, except for the clock. -/
theorem calm_slot (hsn : SlotRun sn N T₀) (h : CalmOk (sn 0) N T₀ l) (i : Fin k) :
    (((sn 0).role i ≠ .neu ∧ ((sn 0).reg i).lab = l) ∨
      ((sn 8).role i ≠ .neu ∧ ((sn 8).reg i).lab = l)) →
    ((sn 0).role i ≠ .neu ∧ ((sn 0).reg i).lab = l) ∧
      (sn 8).reg i = { (sn 0).reg i with T := T₀ + 8 } ∧ (sn 8).pos i = (sn 0).pos i := by
  have a1 := hsn.lo
  have a2 := hsn.hi
  have a3 := hsn.div
  have hS : ∀ (S : Snap n D k) (r : ℕ), Still S l (fun _ : Fin k => False) r := fun _ _ _ g => g.elim
  have hM : ∀ r ≤ 7, Mid (sn 0) (sn r) l (fun _ => False) (sn 0).reg (sn 0).pos (T₀ + r) r := by
    intro r
    induction r with
    | zero => exact fun _ => h.mid
    | succ r ih =>
      intro hr
      exact mid_step (T := T₀ + r) (hsn.round r (by omega)) (hsn.graph r (by omega))
        (hsn.goods r (by omega)) (by omega) (by omega) (by omega) (by omega) (ih (by omega)) h.cast (hS _ _)
  have h7 := hM 7 le_rfl
  have hR := hsn.round 7 (by omega)
  have hg := hsn.goods 7 (by omega)
  have hW : Ways (sn 0) l i (sn 0).reg (sn 0).pos ∧ (((sn 0).reg i).role = .stl →
      ((sn 0).reg i).lab = l → midPos (sn 0) ((sn 0).reg i) ((sn 0).pos i) 8 = (sn 0).pos i) := by
    have key : ∀ m, ((sn 0).reg m).role = .stl → ((sn 0).reg m).two = true →
        ((sn 0).reg m).plen ≤ 3 ∧ ∃ u, pathEnd (sn 0) ((sn 0).pos m) (outs ((sn 0).reg m)) = some u ∧
          pathEnd (sn 0) u (backs ((sn 0).reg m)) = some ((sn 0).pos m) := by
      intro m g1 g2
      exact ⟨(h.home m g1).2.1, h.paths m ⟨g1, fun _ => g2⟩⟩
    refine ⟨fun m _ g1 _ g2 => key m g1 g2, fun g1 _ => ?_⟩
    unfold midPos
    split
    · rename_i h4
      obtain ⟨h5, u, h6, h7⟩ := key i g1 h4
      exact tripPos_back h5 (tripPos_out h5 h6).2 h7
    · rfl
  intro hi
  have hi : ((sn 0).role i ≠ .neu ∧ ((sn 0).reg i).lab = l) := by
    rcases hi with hi | hi
    · exact hi
    · obtain ⟨g1, g2⟩ := mid_back hR hg (by omega) (by omega) h7 (fun _ g => g.elim) i id hi.1 hi.2
      exact ⟨by unfold Snap.role; rcases g2 with g2 | g2 <;> rw [g2] <;> decide, g1⟩
  refine ⟨hi, ?_⟩
  cases hr : (sn 0).role i with
  | neu => exact absurd hr hi.1
  | lead => exact absurd hi.2 (h.none' i hr)
  | stl =>
    obtain ⟨g1, g2⟩ := mid_stl (T := T₀ + 7) hR (hsn.graph 7 (by omega)) hg (by omega) (by omega) (by omega) h7
      h.cast (hS _ _) i id hr hi.2
    rw [ite_eq_left rfl, endReg_plain (h.home i hr).2.2] at g1
    exact ⟨g1, g2.trans (hW.2 hr hi.2)⟩
  | free =>
    obtain ⟨g1, g2⟩ := h7.free i id hr hi.2
    obtain ⟨co, hco, hreg, hpos⟩ := hR.step i
    have hc := hco.good hg
    have hfr : ((sn 7).reg i).role = .free := by rw [g1]; exact hr
    obtain ⟨c1, c2, -⟩ := h.cast.free i id hr hi.2
    unfold outOf at hreg hpos
    rw [core_free ((hg i).free hfr) hc (by omega) (by omega), g1] at hreg hpos
    have hrp := And.intro hreg hpos
    clear hreg hpos
    rw [free_alone (o := { (sn 0).reg i with T := T₀ + 7 }) c1 c2 (fun b hb => (good_cmd (hc b hb)).2)
      (fun b hb g3 g4 => ?_)] at hrp
    · exact ⟨hrp.1, hrp.2.trans g2⟩
    · obtain ⟨m, -, -, rfl⟩ := hco.mem.1 hb
      exact h7.not_lead m id g3 (g4.trans hi.2)
end

/-! ## All trees together -/

section
variable {S₀ S : Snap n D k} {sn : ℕ → Snap n D k} {N T₀ j : ℕ}

theorem growInv_active (h : GrowInv S₀ S N j) {i : Fin k} (hi : S.role i = .lead) :
    Active S₀ (S.reg i).lab :=
  ⟨i, h.leads i hi, ((h.keep i (by rw [h.leads i hi]; decide)).2).symm⟩

/-- The leaders of a snapshot have different labels. -/
theorem growInv_only (h : GrowInv S₀ S N j) {i i' : Fin k} (hi : S.role i = .lead)
    (hi' : S.role i' = .lead) (hl : (S.reg i).lab = (S.reg i').lab) : i = i' := by
  have h1 := h.leads i hi
  have h2 := h.leads i' hi'
  refine h.labels i i' h1 h2 ?_
  rw [← (h.keep i (by rw [h1]; decide)).2, ← (h.keep i' (by rw [h2]; decide)).2, hl]

/-- What the slot lemmas need about the tree of a leader follows from the invariant. -/
theorem growInv_treeOk (h : GrowInv S₀ S N j) (hid : ∀ i i', (S.reg i).id = (S.reg i').id → i = i')
    {ld : Fin k} (hl : S.role ld = .lead) (hr : Resting S ld (S.pos ld)) :
    TreeOk S N (G0 N + 8 * j) (S.reg ld).lab ld (S.pos ld) := by
  refine ⟨hl, rfl, rfl, fun i h1 h2 => growInv_only h h1 hl h2, fun i hi => ?_, fun i hi => ?_, h.home, h.paths,
    h.apart, hr, hid⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h.rest i hi; exact ⟨a1, a2, a5, a4, a7⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h.rest i hi; exact ⟨a6, a8⟩

theorem growInv_calmOk (h : GrowInv S₀ S N j) (hP : ∀ i, PhaseReg N (G0 N) (S₀.reg i)) {l : ℕ}
    (hl : ∀ i, S.role i = .lead → (S.reg i).lab ≠ l) : CalmOk S N (G0 N + 8 * j) l := by
  refine ⟨hl, fun i hi => ?_, h.home, h.paths, fun i h1 h2 => ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h.rest i hi; exact ⟨a1, a2, a5, a4, a7⟩
  · by_cases ha : Active S₀ l
    · have := ((h.done l ha hl).1 i (by rw [h1]; decide) h2).1
      rw [h1] at this; cases this
    · have h3 := (h.frozen i (by rw [h1]; decide) (by rw [h2]; exact ha)).1
      unfold Snap.role at h1
      rw [h3] at h1 ⊢
      have h1 : (S₀.reg i).role = .free := h1
      change (S₀.reg i).probe ≠ 2 ∧ (S₀.reg i).claim = 0
      rcases hP i with g | ⟨lab, r, g, -⟩ | ⟨lab, g⟩ | ⟨lab, s, t, e, g⟩
      · rw [g] at h1; cases h1
      · rw [g] at h1; cases h1
      · rw [g]; exact ⟨by simp [freeReg], rfl⟩
      · rw [g] at h1; cases h1

/-- The register invariant of a round follows from the invariant of a slot. -/
theorem growInv_good (h : GrowInv S₀ S N j) (hP : ∀ i, PhaseReg N (G0 N) (S₀.reg i)) (i : Fin k) :
    Good N (G0 N + 8 * j) (S.reg i) := by
  cases hr : S.role i with
  | neu =>
    left
    obtain ⟨h1, h2, -⟩ := h.neutral i hr
    rw [h2]
    unfold Snap.role at h1
    rcases hP i with g | ⟨lab, r, g, -⟩ | ⟨lab, g⟩ | ⟨lab, s, t, e, g⟩
    · exact g
    all_goals rw [g] at h1; cases h1
  | stl =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h.rest i (by rw [hr]; decide)
    exact Or.inr (Or.inl ⟨rfl, a1, a2, a3, a4, hr, Or.inl a7⟩)
  | free =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h.rest i (by rw [hr]; decide)
    exact Or.inr (Or.inr (Or.inl ⟨rfl, a1, a2, a3, a4, hr, a7⟩))
  | lead =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h.rest i (by rw [hr]; decide)
    have hI := h.lead i hr
    have hm : gMode (S.reg i).mode = true := by
      unfold LeadInv at hI
      dsimp only at hI
      obtain ⟨b, w, r, τ, -, -, -, -, -, -, -, h8⟩ := hI
      cases hh : (S.reg i).mode <;> rw [hh] at h8 <;> first | rfl | exact h8.elim
    refine Or.inr (Or.inr (Or.inr ?_))
    rcases h.carry i hr with ⟨g1, g2⟩ | g
    · refine Or.inr ⟨by omega, g1, (leadInv_zero hI (Or.inr (Or.inr g1))).1,
        rfl, a1, a2, a3, a4, hr, rfl, by (try dsimp only); rw [a7]; rfl, hm⟩
    · exact Or.inl ⟨rfl, a1, a2, a3, a4, hr, g, by rw [a7]; rfl, hm⟩

theorem foreign_moved {S' : Snap n D k} {l : ℕ} (hM : ∀ l, ∃ σ, Moved S S' l σ) {u : Fin n}
    (h : Foreign S l u) : Foreign S' l u := by
  obtain ⟨x, h1, h2, h3⟩ := h
  obtain ⟨σ, hσ⟩ := hM (S.reg x.1).lab
  obtain ⟨g1, -, g3⟩ := hσ.own x ⟨h1, rfl⟩
  exact ⟨σ x, g1.1, by rw [g1.2]; exact h2, g3.trans h3⟩

/-- **The joint induction step from the steps of the trees.**  If in a slot every tree with a leader
makes a step in the sense of `TreeNext`, then the invariant of all trees goes on. -/
theorem growInv_step (hsn : SlotRun sn N (G0 N + 8 * j)) (h : GrowInv S₀ (sn 0) N j)
    (hP : ∀ i, PhaseReg N (G0 N) (S₀.reg i))
    (hstep : ∀ ld, (sn 0).role ld = .lead → TreeNext (sn 0) (sn 8) N (j + 1) ld) :
    GrowInv S₀ (sn 8) N (j + 1) := by
  have hG := hsn.graph 8 le_rfl
  have hist := slot_hist hsn 8 le_rfl
  have hgood := hsn.goods 8 le_rfl
  -- a label belongs to a leader, or its tree does not change
  have hcase : ∀ l, (∃ ld, (sn 0).role ld = .lead ∧ ((sn 0).reg ld).lab = l) ∨
      ((∀ i, (sn 0).role i = .lead → ((sn 0).reg i).lab ≠ l) ∧
        ∀ i, (((sn 0).role i ≠ .neu ∧ ((sn 0).reg i).lab = l) ∨
          ((sn 8).role i ≠ .neu ∧ ((sn 8).reg i).lab = l)) →
          ((sn 0).role i ≠ .neu ∧ ((sn 0).reg i).lab = l) ∧
          (sn 8).reg i = { (sn 0).reg i with T := G0 N + 8 * j + 8 } ∧ (sn 8).pos i = (sn 0).pos i) := by
    intro l
    by_cases hl : ∃ ld, (sn 0).role ld = .lead ∧ ((sn 0).reg ld).lab = l
    · exact Or.inl hl
    · have hl' : ∀ i, (sn 0).role i = .lead → ((sn 0).reg i).lab ≠ l := fun i g1 g2 => hl ⟨i, g1, g2⟩
      exact Or.inr ⟨hl', calm_slot hsn (growInv_calmOk h hP hl')⟩
  have hM' : ∀ l, ∃ σ, Moved (sn 0) (sn 8) l σ := by
    intro l
    rcases hcase l with ⟨ld, h1, rfl⟩ | ⟨-, h1⟩
    · exact (hstep ld h1).sites
    · refine ⟨id, moved_id hG fun i hi => ?_⟩
      obtain ⟨-, g1, g2⟩ := h1 i (hi.imp (fun g => ⟨by rw [g.1]; decide, g.2⟩) fun g => ⟨by rw [g.1]; decide, g.2⟩)
      exact ⟨_, g1, g2⟩
  choose ren hren using hM'
  have hM : ∀ l, ∃ σ, Moved (sn 0) (sn 8) l σ := fun l => ⟨ren l, hren l⟩
  have hF : ∀ l u, Foreign (sn 0) l u → Foreign (sn 8) l u := fun l u => foreign_moved hM
  -- every site comes from a site of the same tree
  have hpull : ∀ y, IsSite (sn 8) y → ∃ x, OwnSite (sn 0) ((sn 8).reg y.1).lab x ∧ ren ((sn 8).reg y.1).lab x = y ∧
      sitePos (sn 0) x = sitePos (sn 8) y := by
    intro y hy
    have hσ := hren ((sn 8).reg y.1).lab
    obtain ⟨x, h1, h2⟩ := hσ.onto y ⟨hy, rfl⟩
    refine ⟨x, h1, h2, ?_⟩
    have h3 := (hσ.own x h1).2.2
    rw [h2] at h3; exact h3.symm
  -- no robot was taken
  have hneu : ∀ i, (sn 0).role i = .neu ↔ (sn 8).role i = .neu := by
    intro i
    constructor
    · intro h1
      by_contra h2
      rcases hcase ((sn 8).reg i).lab with ⟨ld, h3, h4⟩ | ⟨-, h3⟩
      · exact (((hstep ld h3).same i).1 ⟨h2, h4.symm⟩).1 h1
      · exact (h3 i (Or.inr ⟨h2, rfl⟩)).1.1 h1
    · intro h1
      by_contra h2
      exact ((hist i).2.2.1 h2).1 h1
  have hneu' : ∀ i, (sn 0).role i = .neu →
      (sn 8).reg i = (sn 0).reg i ∧ (sn 8).pos i = (sn 0).pos i := by
    intro i h1
    rcases (hist i).2.2.2 h1 with g | g
    · exact g
    · exact absurd ((hneu i).1 h1) g.1
  have hlab : ∀ i, (sn 8).role i ≠ .neu → (sn 0).role i ≠ .neu ∧
      ((sn 8).reg i).lab = ((sn 0).reg i).lab := by
    intro i h1
    have h2 : (sn 0).role i ≠ .neu := fun g => h1 ((hneu i).1 g)
    exact ⟨h2, ((hist i).2.2.1 h2).2⟩
  -- a leader without a tree step has settled
  have hlead : ∀ i, (sn 8).role i = .lead → LeadInv (sn 8) N (j + 1) i ∧
      (((sn 8).reg i).claim = 0 → ((sn 8).reg i).ok = 0) := by
    intro i hi
    rcases (hstep i ((hist i).2.1 hi)).next (hF _) with g | g
    · exact g.2
    · rw [hi] at g; cases g.1
  have hhome : ∀ i, (sn 8).role i = .stl → (((sn 8).reg i).here = 1 ∧ ((sn 8).reg i).plen ≤ 3 ∧
      ((sn 8).reg i).trip = if ((sn 8).reg i).two then 2 else 0) ∧
      (((sn 8).reg i).two = true → ∃ T, (sn 8).reg i = { (sn 0).reg i with T := T } ∧
        (sn 8).pos i = (sn 0).pos i) := by
    intro i hi
    have hi' : (sn 8).role i ≠ .neu := by rw [hi]; decide
    rcases hcase ((sn 8).reg i).lab with ⟨ld, h3, h4⟩ | ⟨-, h3⟩
    · exact (hstep ld h3).home i hi h4.symm
    · obtain ⟨-, g1, g2⟩ := h3 i (Or.inr ⟨hi', rfl⟩)
      have g3 : (sn 0).role i = .stl := by unfold Snap.role at hi ⊢; rw [g1] at hi; exact hi
      refine ⟨?_, fun _ => ⟨_, g1, g2⟩⟩
      rw [g1]; exact h.home i g3
  refine ⟨h.labels, ?_, ?_, ?_, ?_, ?_, fun i hi => (hhome i hi).1, ?_, ?_, ?_, ?_, ?_,
    fun i hi => h.leads i ((hist i).2.1 hi), fun i hi => (hlead i hi).1, ?_, fun i hi => (hlead i hi).2, ?_⟩
  · -- paths
    intro i hi
    obtain ⟨T, g1, g2⟩ := (hhome i hi.1).2 (hi.2 rfl)
    obtain ⟨g3, -, g4⟩ := site_same (l := ((sn 0).reg i).lab) hG g1 g2 true
    have g5 := g3.1 ⟨hi, by (try dsimp only); rw [g1]⟩
    obtain ⟨u, q1, q2⟩ := h.paths i g5.1
    refine ⟨u, g4.trans q1, ?_⟩
    rw [pathEnd_congr hG, g2, g1]; exact q2
  · -- apart
    intro x y v hx hy h1 h2
    obtain ⟨x', a2, a3, a4⟩ := hpull x hx
    obtain ⟨y', b2, b3, b4⟩ := hpull y hy
    have e : x' = y' := h.apart x' y' v a2.1 b2.1 (a4.trans h1) (b4.trans h2)
    subst e
    rw [← a3, ← b3, ← a2.2, ← b2.2]
  · -- neutralApart
    intro i hi
    have hi0 := (hneu i).2 hi
    obtain ⟨g1, g2⟩ := h.neutralApart i hi0
    refine ⟨fun x hx g => ?_, fun m hm g => ?_⟩
    · obtain ⟨x', a2, a3, a4⟩ := hpull x hx
      exact g1 x' a2.1 (a4.trans (g.trans (by rw [(hneu' i hi0).2])))
    · have hm0 := (hneu m).2 hm
      exact g2 m hm0 (by rw [← (hneu' i hi0).2, ← (hneu' m hm0).2]; exact g)
  · -- neutral
    intro i hi
    have hi0 := (hneu i).2 hi
    obtain ⟨g1, g2, g3⟩ := h.neutral i hi0
    exact ⟨g1, (hneu' i hi0).1.trans g2, (hneu' i hi0).2.trans g3⟩
  · -- rest
    intro i hi
    have e : G0 N + 8 * (j + 1) = G0 N + 8 * j + 8 := by omega
    rw [e]
    have g1 : ((sn 8).reg i).N = N ∧ ((sn 8).reg i).T = G0 N + 8 * j + 8 ∧
        ((sn 8).reg i).fresh = false ∧ ((sn 8).reg i).walk = false := by
      rcases hgood i with g | g | g | g | ⟨-, -, -, g⟩
      · exfalso; apply hi; unfold Snap.role; rw [g]; rfl
      all_goals exact ⟨g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1⟩
    refine ⟨g1.1, g1.2.1, g1.2.2.1, g1.2.2.2, ?_⟩
    rcases hcase ((sn 8).reg i).lab with ⟨ld, h3, h4⟩ | ⟨-, h3⟩
    · exact (hstep ld h3).still i hi h4.symm
    · obtain ⟨q1, q2, -⟩ := h3 i (Or.inr ⟨hi, rfl⟩)
      obtain ⟨-, -, -, -, q3⟩ := h.rest i q1.1
      rw [q2]; exact q3
  · -- keep
    intro i hi
    obtain ⟨g1, g2⟩ := h.keep i hi
    obtain ⟨g3, g4⟩ := (hist i).2.2.1 g1
    exact ⟨g3, g4.trans g2⟩
  · -- taken
    intro i h1 h2
    obtain ⟨g1, g2⟩ := hlab i h2
    rw [g2]; exact h.taken i h1 g1
  · -- frozen
    intro i h1 h2
    obtain ⟨g1, g2⟩ := hlab i h1
    rcases hcase ((sn 8).reg i).lab with ⟨ld, h3, h4⟩ | ⟨-, h3⟩
    · exact absurd (h4 ▸ growInv_active h h3) h2
    · obtain ⟨-, q2, q3⟩ := h3 i (Or.inr ⟨h1, rfl⟩)
      obtain ⟨q4, q5⟩ := h.frozen i g1 (by rw [← g2]; exact h2)
      refine ⟨?_, q3.trans q5⟩
      rw [q2, q4]
  · -- oldSite
    intro i hi
    obtain ⟨σ, hσ⟩ := hM (S₀.reg i).lab
    exact (hσ.own_iff _).2 (h.oldSite i hi)
  · -- oldNeutral
    intro i hi
    rcases h.oldNeutral i hi with ⟨m, g1, g2⟩ | ⟨x, g1, g2⟩
    · exact Or.inl ⟨m, (hneu m).1 g1, (hneu' m g1).2.trans g2⟩
    · obtain ⟨σ, hσ⟩ := hM ((sn 0).reg x.1).lab
      obtain ⟨q1, -, q2⟩ := hσ.own x ⟨g1, rfl⟩
      exact Or.inr ⟨σ x, q1.1, q2.trans g2⟩
  · -- carry
    intro i hi
    right
    rcases hgood i with g | g | g | g | ⟨g, -⟩
    · unfold Snap.role at hi; rw [g] at hi; cases hi
    · exact absurd (hi.symm.trans g.2.2.2.2.2.1) (by decide)
    · exact absurd (hi.symm.trans g.2.2.2.2.2.1) (by decide)
    · exact g.2.2.2.2.2.2.1
    · omega
  · -- done
    intro l ha hl
    rcases hcase l with ⟨ld, h3, h4⟩ | ⟨h2, h3⟩
    · subst h4
      rcases (hstep ld h3).next (hF _) with g | ⟨-, g⟩
      · refine absurd ?_ (hl ld g.1)
        exact ((hist ld).2.2.1 (by rw [h3]; decide)).2
      · exact g
    · obtain ⟨g1, r, τ, g2⟩ := h.done l ha h2
      refine ⟨fun i q1 q2 => ?_, ?_⟩
      · obtain ⟨q3, q4, -⟩ := h3 i (Or.inr ⟨q1, q2⟩)
        obtain ⟨q5, q6⟩ := g1 i q3.1 q3.2
        unfold Snap.role at q5 ⊢
        rw [q4]; exact ⟨q5, q6⟩
      · obtain ⟨σ, hσ⟩ := hM l
        exact ⟨_, _, treeInv_moved hG hσ (fun g => g.elim) g2⟩

/-- A leader whose mode in the next slot is covered here: RET, UNCOVER, or stopped. -/
def Light (S : Snap n D k) (j : ℕ) (ld : Fin k) : Prop :=
  (S.reg ld).mode = .ret ∨ (S.reg ld).mode = .uncover ∨ ((S.reg ld).mode = .idle ∧ 0 < j)

/-- The step of one tree in the modes RET and UNCOVER and for a stopped leader. -/
theorem light_next (hsn : SlotRun sn N (G0 N + 8 * j)) (h : GrowInv S₀ (sn 0) N j)
    (hid : ∀ i i', ((sn 0).reg i).id = ((sn 0).reg i').id → i = i') {ld : Fin k}
    (hl : (sn 0).role ld = .lead) (hm : Light (sn 0) j ld) :
    TreeNext (sn 0) (sn 8) N (j + 1) ld := by
  have hI := h.lead ld hl
  obtain ⟨-, hc, hr⟩ := leadInv_zero hI (hm.imp id (Or.imp id And.left))
  have hT := growInv_treeOk h hid hl hr
  have hok := h.answer ld hl hc
  have hcar : ((sn 0).reg ld).carry = true := by
    rcases h.carry ld hl with ⟨g1, g2⟩ | g
    · rcases hm with g | g | g
      · rw [g1] at g; cases g
      · rw [g1] at g; cases g
      · omega
    · exact g
  rcases hm with g | g | ⟨g, hj⟩
  · by_cases hd : ((sn 0).reg ld).dep = 0
    · exact unc_next hsn hT hcar hok hI (Or.inr ⟨g, hd⟩)
    · exact ret_next hsn hT hcar hok hI g hd
  · exact unc_next hsn hT hcar hok hI (Or.inl g)
  · exact idle_next hsn hT hcar hok (by omega) hj hI g

/-- **The induction step of `GrowInvOk` in a run**, for the slots in which every leader is in the mode
RET or UNCOVER or has stopped. -/
theorem growInv_light (R : Run n D k) (hs : Sync R) (s j : ℕ)
    (hU : Unified (snap R (start s)) (snap R (slotT s 0)) (2 ^ s)) (hj : j + 1 < growSlots s)
    (h : GrowInv (snap R (slotT s 0)) (snap R (slotT s j)) (2 ^ s) j)
    (hm : ∀ ld, (snap R (slotT s j)).role ld = .lead → Light (snap R (slotT s j)) j ld) :
    GrowInv (snap R (slotT s 0)) (snap R (slotT s (j + 1))) (2 ^ s) (j + 1) := by
  have hsn : SlotRun (fun r => snap R (slotT s j + r)) (2 ^ s) (G0 (2 ^ s) + 8 * j) := by
    refine ⟨fun r _ => snap_round R hs _, growInv_good h hU.regs, ?_, by omega, ?_⟩
    · unfold G0; omega
    · unfold L0; unfold growSlots at hj; omega
  have e : slotT s (j + 1) = slotT s j + 8 := by unfold slotT; omega
  rw [e]
  refine growInv_step hsn h hU.regs fun ld hl => light_next hsn h (fun i i' g => ?_) hl (hm ld hl)
  have e2 : ∀ i, ((snap R (slotT s j + 0)).reg i).id = R.lab i := fun i => by
    unfold snap
    rw [view_id, R.label_eq]; rfl
  exact R.hlab (by rw [← e2, ← e2]; exact g)
end

end MobilityMatters.Survey.Dispersion.SyncLinearGrow
