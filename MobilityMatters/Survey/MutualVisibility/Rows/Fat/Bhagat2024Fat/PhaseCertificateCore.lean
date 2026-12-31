module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.SafetyInv
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.EntrantsS2Look
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.EntrantsS2Rule
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.ArrangedInv
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS1AlignSight
public import MobilityMatters.Survey.MutualVisibility.Shared.P1BVmove
public import MobilityMatters.Survey.MutualVisibility.Shared.P1BOff
public import MobilityMatters.Survey.MutualVisibility.Shared.DupLsUnitSq
public import MobilityMatters.Survey.MutualVisibility.Shared.PtExt

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): the prefix phase certificate, core (#3721)

Design prerequisite of hub task #924.  The run facts of `bhagatProg` that the safety pieces
(`SafetyInv.LookSafe`) and the entrant pieces need were stated as **whole-run** facts and proved
through `EntrantsS2Sep.sep_all → Safety.safety`, which closes import cycles (#3524, #3526, #3628,
#3689).  This file replaces them by a **prefix certificate indexed by event time**: one joint
induction over `Inv r s ∧ Q s` for `s ≤ t`, in which every *Look* piece and every phase clause
receives the certificate on the prefix `s ≤ t` only.

Split of 14 Dec (13:5x ruling): this core holds the definitions and every proved lemma, in the
namespace `PhaseCertificate` (unchanged names; files that used `PhaseCertificate.X` only need the
import `PhaseCertificateCore`).  The six obligations are the pieces P1–P6 (one file each,
importing this core), all PROVED; `PhaseCertificate.lean` assembles the certificate from P1–P5.  Imports: `SafetyInv`,
`EntrantsS2Look`, `EntrantsS2Rule`, `ArrangedInv` and the geometry leaf `PivotsS1AlignSight`
(with them `Bridge`, `Program`, `Stmts`); never `Safety`, the `Entrants*` consumers,
`PivotsS1Inv` or the `Arranged` consumers.

| source | Lean name | status |
|---|---|---|
| joint safety/phase induction (engine reading of `.touchAtRest`) | `cert_induction`, `swept_of_cert` | PROVED |
| pending Look snapshots (engine) | `snap_prefix` | PROVED |
| colour closure of the pivot family | `q_rule`, `q_stay` | PROVED |
| #3689 time-bounded form | `cand_one_piv_of_entrants` | PROVED (CONDITIONAL: entrant clause up to `t`, carried by `PhaseQ`) |
| separation on the prefix (replaces `SepAll.sep_all` at times `≤ t`) | `sep_of_inv`, `sep_prefix` | PROVED |
| [Bhagat2024Fat] Lemma 3.1, exact entrant transition (stale *Compute*s) | `viewAt`, `Entrants`, `NoEntryRule`, `entrants_step_rule` | DEFINED / PROVED (CONDITIONAL: `NoEntryRule` up to `t`) |
| [Bhagat2024Fat] §3.2 case S1, clause before the ready time (copy of `PivotsS1Inv.G`, #3500) | `ReadyS1`, `NE`, `EN`, `G` | DEFINED |
| initialization of the S1 clause | `g_zero` | PROVED |
| S1 clause on the prefix | `g_prefix` | PROVED (CONDITIONAL: one-step piece, = P1) |
| witnesses for #3689 / #3524, #3527 / #3526, #3528, #3529 | `g_ent`, `entrants_of_g` / `g_hpos`, `g_unmoved` / `g_hcm` | PROVED |
| `pivot` outputs keep the robot in place | `piv_rule_tgt`, `piv_grule_tgt`, `piv_pending`, `ready_pending`, `pivot_target` | PROVED |
| stale *Compute* of a leader / of an `off`/`mid` robot (rule level) | `pivot_quiet`, `select_quiet` | PROVED |
| weakened ready condition (`ReadyAt` clause (a) fails at the first S1 ready time) | `ReadyW`, `readyW_of_readyAt`, `ArrInvW` | DEFINED / PROVED |
| §3.3 weak-cut initialization, snapshot provenance, clearance | `snap_since`, `arr_init_w`, `hDest_clearance` | PROVED |
| step premises of the `win_step` leaves (16 Dec 01:30 ruling on #3999, 03:1x ruling on #3998) | `FreshLookClear`, `StaleClear`, `BandSight` | DEFINED; owed by the caller `PhaseCertArrStep` (`fresh_look_clear`, `stale_clear`, `band_sight`, PROVED there) |
| fifth `Win` extension (16 Dec 01:1x ruling: #3995 gap 1–3, #3997, #3999) | `FreeSide`, `ExpNoFree`, `AlignPathMv`, `CutQuiet` (in `CutClean`, proved by `readyW_cut`), `ExpSight` in decision form (A) and finished-arc sight (B) | DEFINED; `CutQuiet` PROVED at the cut; preservation PROVED in `PhaseCertArrStep` (`exp_step`, `win_step`) and its leaves |
| 16 Dec ruling on W3998F and W3999c (restub of #3998, #3999) | `ExpAnchor`; `OffClear` split (before an expansion at `cxAt`; during an expansion at the original centre of every anchor, with `0 < \|x - c\| < R` for landed robots) (22 Dec: `FreeSideMv4` removed, refuted by W3998G and used by nothing) | DEFINED; `win_init` PROVED for the new clauses; preservation PROVED by `win_off` (#3999) and `win_dodge` (#3998) |
| first ready cut (15 Dec: also the clean cut `CutClean`: no held `off`/`mid` snapshot outputs `align1`/`move1`, from `single`, nor a colour of `candFam ∪ pivFam`, from `NoEntryRule (T-1)`) | `readyW_cut`, `first_s1_readyW`, `CutAlign`, `CutClean`, `HeldNoEntry`, `heldNoEntry_of_rule`, `select_not_align`, `b_off_eq`, `cutAlign_of_single` | DEFINED / PROVED (CONDITIONAL: prefix, `NoEntryRule (T-1)`, gap; all supplied in `cert_s1_of`) |
| no two-pivot view before the first ready time; pivot heights never decrease | `g_no_two`, `q_height`, `pivot_height` | PROVED |
| §3.5 expansion entry and history (reduction of the dead state to a first dodge) | `LockedView`, `expansion_guard`, `expansion_origin`, `waitingCol`, `waiting_exit`, `waiting_until_dodge`, `locked_waiter`, `expansion_dodge_witness` | DEFINED / PROVED |
| phase certificate: entrant clause in every phase, pre-ready clause or `ArrInvW` window from the first ready time | `PostQ`, `PhaseQ` | DEFINED |
| step obligations as exact propositions, all PROVED in the piece files (pieces P2, P3; P3 split into its `ArrInv` and `Win` halves, 15 Dec; third extension: the successor `ExpNoDodge` first, `NoEntryRule` up to `t` given) | `NoEntryObl`, `ArrStepObl`, `ExpNoDodgeStepObl`, `ArrInvStepObl`, `WinStepObl` / `arrStepObl_of` | DEFINED / PROVED; the obligations are PROVED by `PhaseCertNoEntry.no_entry_s1` and `PhaseCertArrStep.arr_step`, `exp_step`, `arr_inv_step`, `win_step` |
| window clauses of the arranged phase (15 Dec rulings; findings #3808–#3811, #3814, #3815, #3849; second ruling: `ExpNoAlign`, `VertexLow`, `OffStill`, `AlignHist` extended to `move2` and held snapshots) | `mvFam`, `EmoveExp`, `ExpSight`, `Spacing`, `DodgeExcl`, `OffClear`, `AlignHist`, `ExpNoAlign`, `VertexLow`, `OffStill`, `Win`; third ruling (15 Dec 09:44): `Landed`, `HeldNoEntry`, `ExpNoDodge`, `DodgeHeld`, `VertexHigh`; fourth ruling (15 Dec, findings #3937, #3938, #3940): `AlignPath`, `MvSide`, `DodgePath`, `VertexRows` (grouped with `DodgeHeld`) | DEFINED (statements proposed from the findings; their preservation is `ExpNoDodgeStepObl` and `WinStepObl`, PROVED in `PhaseCertArrStep` (`exp_step`, `win_step`); `HeldNoEntry`: `heldNoEntry_step`, PROVED here) |
| 19 Dec ruling (B): the dodge part of `ExpNoDodge` | `ExpNoDodge'`, `expNoDodge'_of` | DEFINED / PROVED; its step is `PhaseCertArrStepExpND.exp_nd'`; not a clause of `Win` (`ExpNoDodge` and `FreeSide` are) and used by nothing |
| one step of `HeldNoEntry` (stale branch-4 snapshots) | `heldNoEntry_step` | PROVED (from `NoEntryRule` up to `t`, given to the step) |
| initialization of `Win` at a weak clean cut | `readyW_cols`, `win_init` | PROVED |
| `off`/`mid` outputs keep the robot in place; one step of `OffStill` | `offmid_rule_tgt`, `offmid_grule_tgt`, `offmid_pending`, `offStill_step` | PROVED |
| `expansion` outputs keep the robot in place (`ExpStill`) | `exp_rule_tgt`, `exp_grule_tgt`, `exp_pending` | PROVED |
| `EmoveExp` rule facts and step | `emove_src`, `exp_exit`, `emoveExp_step_kept`, `EmoveEntryObl`, `emoveExp_step` | PROVED (CONDITIONAL: `emoveExp_step` on `EmoveEntryObl`, the stale `vertex` *Compute*) |
| #3405 final-`x` gap at the first S1 ready time | `S1GapObl` / `s1_gap`, `s1GapObl_of` | DEFINED / PROVED |
| plane geometry: a robot more than `2` above robot `n` sees a robot not below `n` | `sees_line` (helpers `pc_*`, applications of `Shared.dus_*`) | PROVED |
| plane geometry F3 (upward fat sight): a robot with a robot above it sees a robot strictly above it, below a chosen height | `sees_up`, `sees_up_of_above` | PROVED |
| [Bhagat2024Fat] §3.3 rule of an end (outward `hSide`, `hDest`, `vDest`; frame flips) | `Inward`, `Witness`, `hSide_inward`, `hDest_dir`, `hDest_gap`, `vDest_dir`, `x_fixed`, `off_cand_out`, `vmove_out`, `end_dir`, `flipO`, `inward_flip`, `witness_flip`, `g_end_dir`, `g_x_fixed`, `g_hDest_gap` | DEFINED / PROVED |
| §3.3 S1 history: the ends move outward only; after its horizontal move an end stays `14` outward | `Ext`, `XA`, `XB`, `xa_step`, `xa_mono`, `look_facts`, `xi_step`, `xi_zero`, `xi_all` | DEFINED / PROVED |
| case data (S1 ends; S2 pre-ready clause with run-chosen second pivot; dead state `D` of #3627) | `S1Config`, `S2Pre`, `DeadState` | DEFINED |
| init and preservation of `PhaseQ` (pre-ready step, first-ready cut via `arr_init_w`, arranged step) | `col_zero`, `not_ready_zero`, `readyS1_of_readyW`, `g_swap`, `phase_step`, `cert_phase` | PROVED (CONDITIONAL: the hypotheses, discharged by the pieces in `PhaseCertificate.lean`) |
| case S1 from the pieces | `cert_s1_of` | PROVED (CONDITIONAL: P1 `hstep`, P2 `NoEntryObl`, P3 `ArrStepObl`, P4 `hlook`) |
| R0 (run-indexed) / R1 / R4 interfaces | `LookSafeS1`, `lookSafeS1_of_lookSafe` / `phaseQ_entrants` / `phaseQ_post` | DEFINED / PROVED |

Removed on 14 Dec (ruling): `EntryView`, `NoEntryLook`, `entrants_step`, `noEntryRule_of_look`
(superseded by `NoEntryRule`), `LookSafeQ`, `lookSafeQ_of_lookSafe` (superseded by `LookSafeS1`).
Duplicated until the migration: `ReadyS1`, `NE`, `EN`, `G` copy `PivotsS1Inv`.

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.EntryRule

noncomputable section

/-! ## The joint prefix induction -/

/-- **The joint induction** (replaces `Safety.safety_of_looks`): if the invariant and a phase
clause `Q` hold at `0`, every idle *Look* gets a separated reservation given both on the prefix,
and `Q` is kept given both on the prefix and `Inv` after the step, then both hold at every time. -/
theorem cert_induction {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (Q : ℕ → Prop) (h0 : Inv r 0) (hq0 : Q 0)
    (hlook : ∀ t i, (∀ s ≤ t, Inv r s ∧ Q s) → r.ev t = .look i →
      (r.state t).phase i = .idle → ∀ j, j ≠ i → SepAt r (t + 1) i j)
    (hq : ∀ t, (∀ s ≤ t, Inv r s ∧ Q s) → Inv r (t + 1) → Q (t + 1)) :
    ∀ t, Inv r t ∧ Q t := by
  have hall : ∀ t, ∀ s ≤ t, Inv r s ∧ Q s := by
    intro t
    induction t with
    | zero =>
      intro s hs
      obtain rfl : s = 0 := Nat.le_zero.1 hs
      exact ⟨h0, hq0⟩
    | succ t ih =>
      intro s hs
      rcases Nat.lt_or_ge s (t + 1) with hlt | hge
      · exact ih s (Nat.lt_succ_iff.1 hlt)
      · obtain rfl : s = t + 1 := le_antisymm hs hge
        have hinv : Inv r (t + 1) := by
          by_cases hl : ∃ i, r.ev t = .look i
          · obtain ⟨i, hev⟩ := hl
            by_cases hb : (r.state t).phase i = .idle
            · exact inv_look_of_sep r t i hev (ih t le_rfl).1 (hlook t i ih hev hb)
            · exact inv_look_busy r t i hev hb (ih t le_rfl).1
          · exact si_inv_succ r t (fun j hj => hl ⟨j, hj.1⟩) (ih t le_rfl).1
        exact ⟨hinv, hq t ih hinv⟩
  exact fun t => hall t t le_rfl

/-- The certificate gives the swept check of every step. -/
theorem swept_of_cert {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (Q : ℕ → Prop) (h : ∀ t, Inv r t ∧ Q t) (t : ℕ) :
    SweptFree .touchAtRest (r.posAt t) (r.posAt (t + 1)) :=
  swept_of_inv r t (h t).1

/-! ## Pending Look snapshots -/

/-- **Stale Looks**: a snapshot held at `t` was taken by an idle *Look* at a time `m < t`, it is
the configuration of time `m`, and every clause holding on the prefix `≤ t` holds at `m`. -/
theorem snap_prefix {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (X : ℕ → Prop) (t : ℕ) (i : Fin k) (a : PlaneAdv k) (cf : Fin k → P × Col)
    (hX : ∀ s ≤ t, X s) (h : (r.state t).phase i = .looked a cf) :
    ∃ m, m < t ∧ r.ev m = .look i ∧ (r.state m).phase i = .idle ∧ a = r.adv m ∧
      cf = (fun j => (r.posAt m j, colAt r m j)) ∧ colAt r t i = colAt r m i ∧ X m := by
  obtain ⟨m, hm, hl, hi, ha, hcf, hcol⟩ := EntryLook.el_inv r t i a cf h
  exact ⟨m, hm, hl, hi, ha, hcf.trans rfl, hcol, hX m hm.le⟩

/-! ## The entrant clause and its stale-Compute transition -/

/-- The global view of robot `l` at time `m`. -/
def viewAt {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (m : ℕ) (l : Fin k) :
    Finset (P × Col) :=
  gviewF (fun j => (r.posAt m j, colAt r m j)) l

/-- **Entrant clause up to `t`**: no robot outside `A` shows a colour of `candFam ∪ pivFam` at a
time `≤ t`. -/
def Entrants {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (A : Finset (Fin k)) (t : ℕ) : Prop :=
  ∀ s ≤ t, ∀ l ∉ A, colAt r s l ∉ candFam ∪ pivFam

/-! ## Closure of the pivot family and the time-bounded `cand_one_piv` -/

/-- The pivot colours with `horizontal move` and `align move`. -/
def qFam : Finset Col := {cHmove, cAmove, cPivot, cPrefree, cFree, cExpansion, cPemove, cExpanded}

/-- **Rule-level closure**: `bRule` keeps a colour of `qFam` in `qFam`. -/
theorem q_rule (p : P) (col : Col) (O : Finset (P × Col)) (h : col ∈ qFam) :
    (bRule p col O).1 ∈ qFam := by
  have hc : col = cHmove ∨ col = cAmove ∨ col = cPivot ∨ col = cPrefree ∨ col = cFree ∨ col = cExpansion ∨
      col = cPemove ∨ col = cExpanded := by
    revert h; revert col; decide
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp (config := {decide := true}) only [bRule, ite_true, ite_false]
  all_goals
    first
    | decide
    | (unfold hmoveRule; split_ifs <;> (dsimp only; decide))
    | (unfold pivotRule; split_ifs <;> (dsimp only; decide))
    | (unfold prefreeRule; split_ifs <;> (dsimp only; decide))
    | (unfold freeRule; split_ifs <;> (dsimp only; decide))
    | (unfold expRule; split_ifs <;> (dsimp only; decide))
    | (unfold expandedRule; split_ifs <;> (dsimp only; decide))

/-- A robot showing a colour of `qFam` keeps one. -/
theorem q_stay {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (s : ℕ) (i : Fin k)
    (h : colAt r s i ∈ qFam) : ∀ u, s ≤ u → colAt r u i ∈ qFam := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => exact h
  | succ u _ ih =>
    by_cases hne : colAt r (u + 1) i = colAt r u i
    · rw [hne]; exact ih
    · obtain ⟨m, -, -, -, hcm, σ, -, hc⟩ := EntryLook.entry_look inst r d hadm u i hne
      rw [hc]
      exact q_rule _ _ _ (by rw [hcm]; exact ih)

/-- **#3689, time-bounded**: if a robot shows `cand` at `t` and only the robots `a`, `b` showed a
colour of `candFam ∪ pivFam` up to `t`, then at every time `s ≤ t` at most one robot shows a
pivot colour. -/
theorem cand_one_piv_of_entrants {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (i : Fin k)
    (hcol : colAt r t i = cCand) (a b : Fin k) (hent : Entrants r {a, b} t) :
    ∀ s ≤ t, ∀ l m : Fin k, colAt r s l ∈ pivFam → colAt r s m ∈ pivFam → l = m := by
  intro s hs l m hl hm
  have hmem : ∀ u ≤ t, ∀ x : Fin k, colAt r u x ∈ candFam ∪ pivFam → x = a ∨ x = b := by
    intro u hu x hx
    by_contra hn
    have hn' : x ∉ ({a, b} : Finset (Fin k)) := by simpa using hn
    exact hent u hu x hn' hx
  have hpl : ∀ c, c ∈ pivFam → c ∈ candFam ∪ pivFam := fun c hc => Finset.mem_union_right _ hc
  have hi := hmem t le_rfl i (by rw [hcol]; decide)
  have hla := hmem s hs l (hpl _ hl)
  have hma := hmem s hs m (hpl _ hm)
  have hpq : ∀ c, c ∈ pivFam → c ∈ qFam := by decide
  have hni : colAt r s i ∉ pivFam := by
    intro hp
    have := q_stay inst r d hadm s i (hpq _ hp) t hs
    rw [hcol] at this
    exact absurd this (by decide)
  by_contra hlm
  rcases hi with rfl | rfl <;> rcases hla with rfl | rfl <;> rcases hma with rfl | rfl <;>
    first
    | exact hlm rfl
    | exact hni hl
    | exact hni hm


/-! ## Separation on the prefix (replaces `SepAll.sep_all` at times `≤ t`) -/

/-- The invariant at `t` gives the separation of the positions at `t`. -/
theorem sep_of_inv {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (h : Inv r t) : ∀ a b, a ≠ b → 2 ≤ dist (r.posAt t a) (r.posAt t b) :=
  fun a b hab => (h a b hab (r.posAt t a)
    (show r.posAt t a ∈ res r t a from left_mem_segment ℝ _ _) (r.posAt t b)
    (show r.posAt t b ∈ res r t b from left_mem_segment ℝ _ _)).1

/-- **Separation on the prefix**: the certificate up to `t` separates the robots at every
`s ≤ t` (what `SepAll.sep_all` gave at the *Look* times of the step pieces). -/
theorem sep_prefix {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (X : ℕ → Prop) (t : ℕ) (h : ∀ s ≤ t, Inv r s ∧ X s) :
    ∀ s ≤ t, ∀ a b, a ≠ b → 2 ≤ dist (r.posAt s a) (r.posAt s b) :=
  fun s hs => sep_of_inv r s (h s hs).1

/-! ## The exact entrant transition -/

/-- **No entering rule outside `A` up to `t`**: at every idle *Look* at a time `≤ t` of a robot
outside `A` not showing a colour of `candFam ∪ pivFam`, the rule (for either frame sign) does not
output such a colour.  Weaker than `NoEntryLook` (which forbids the views themselves), and the
form the arranged phase can supply: there `off` robots see `mid` robots (branch 2 views) without
entering. -/
def NoEntryRule {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (A : Finset (Fin k)) (t : ℕ) : Prop :=
  ∀ m ≤ t, ∀ l ∉ A, r.ev m = .look l → (r.state m).phase l = .idle →
    colAt r m l ∉ candFam ∪ pivFam → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).1 ∉ candFam ∪ pivFam

/-- **The exact stale-Compute transition of the entrant clause**. -/
theorem entrants_step_rule {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (A : Finset (Fin k))
    (t : ℕ) (h0 : ∀ l ∉ A, colAt r 0 l ∉ candFam ∪ pivFam) (hno : NoEntryRule r A t) :
    Entrants r A (t + 1) := by
  intro s hs
  induction s with
  | zero => exact h0
  | succ s ih =>
    intro l hl
    have ih' := ih (by omega)
    by_cases hne : colAt r (s + 1) l = colAt r s l
    · rw [hne]; exact ih' l hl
    · obtain ⟨m, hms, hlook, hidle, hcm, σ, hσ, hc⟩ := EntryLook.entry_look inst r d hadm s l hne
      have hcolm : colAt r m l ∉ candFam ∪ pivFam := by rw [hcm]; exact ih' l hl
      rw [hc]
      exact hno m (by omega) l hl hlook hidle hcolm σ hσ

/-! ## Case S1 before the first ready time: the clause `G` (as `PivotsS1Inv.G`, #3500)

Copies of `PivotsS1Inv.Ready`, `NE`, `EN`, `G` (that file imports `EntrantsS2Sep → Safety`, so it
cannot be imported here); the migration makes `PivotsS1Inv` use these. -/

/-- A ready time of case S1 (as `PivotsS1Inv.Ready`). -/
def ReadyS1 {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) : Prop :=
  ∃ x y : Fin k, x ≠ y ∧ colAt r t x = cPivot ∧ colAt r t y = cPivot ∧
    r.posAt t x 1 = r.posAt t y 1 ∧
    ∀ l, l ≠ x → l ≠ y → (colAt r t l = cOff ∨ colAt r t l = cMid) ∧
      r.posAt t l 1 + 8 < r.posAt t x 1

/-- A robot other than the ends (as `PivotsS1Inv.NE`). -/
def NE {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst) (Y : ℝ) (t : ℕ)
    (l : Fin k) : Prop :=
  (colAt r t l = cOff ∨ colAt r t l = cMid) ∧ r.posAt t l = inst.start l ∧
    (inst.start l 1 < Y → colAt r t l = cOff) ∧
    ∀ y : P, (r.state t).phase l = .moving y → y = inst.start l

/-- An end of the topmost line (as `PivotsS1Inv.EN`). -/
def EN {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst) (Y : ℝ) (t : ℕ)
    (c : Fin k) : Prop :=
  ((colAt r t c = cOff ∨ colAt r t c = cCand) ∧ r.posAt t c = inst.start c ∧
      ∀ y : P, (r.state t).phase c = .moving y → y = inst.start c) ∨
  (colAt r t c = cVmove ∧ Y ≤ r.posAt t c 1 ∧ (r.posAt t c 1 ≤ Y → r.posAt t c = inst.start c) ∧
      ((∃ y : P, (r.state t).phase c = .moving y ∧ Y + 8 < y 1) ∨
        ((∀ y : P, (r.state t).phase c ≠ .moving y) ∧ Y + 8 < r.posAt t c 1))) ∨
  ((colAt r t c = cHmove ∨ colAt r t c = cAmove ∨ colAt r t c = cPivot) ∧
      Y + 8 < r.posAt t c 1 ∧ ∀ y : P, (r.state t).phase c = .moving y → Y + 8 < y 1)

/-- The S1 clause at `t` (as `PivotsS1Inv.G`). -/
def G {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst) (Y : ℝ) (a b : Fin k)
    (t : ℕ) : Prop :=
  ∀ l, (l ≠ a → l ≠ b → NE inst r Y t l) ∧ (l = a ∨ l = b → EN inst r Y t l)

/-- **Initialization** of the S1 clause: every robot `off`, idle, at its start. -/
theorem g_zero {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (Y : ℝ) (a b : Fin k) :
    G inst r Y a b 0 := by
  have h0 : r.c₀ = PlaneInstance.initialConf axes_fat ((bhagatProg.run k).at inst.pattern) rfl
      inst := hadm.1
  have hc : ∀ l, colAt r 0 l = cOff := fun l => by
    show (r.c₀ l).1.2 = cOff
    rw [h0]; rfl
  have hp : ∀ l, r.posAt 0 l = inst.start l := fun l => by
    show (r.c₀ l).1.1 = inst.start l
    rw [h0]; rfl
  have hph : ∀ l (y : P), (r.state 0).phase l ≠ .moving y := fun l y h => by
    simp [Assemble.PlaneEvents.ERun.state] at h
  intro l
  exact ⟨fun _ _ => ⟨Or.inl (hc l), hp l, fun _ => hc l, fun y h => absurd h (hph l y)⟩,
    fun _ => Or.inl ⟨Or.inl (hc l), hp l, fun y h => absurd h (hph l y)⟩⟩

/-- **The S1 clause on the prefix**: from the one-step piece (`PivotsS1Inv.iv_step` with the
separation on the prefix in place of `sep_all`), `G` holds at every `s ≤ T` before which no time
is ready and the invariant holds. -/
theorem g_prefix {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (Y : ℝ) (a b : Fin k)
    (hstep : ∀ t, (∀ s ≤ t, G inst r Y a b s) → (∀ s ≤ t, ¬ ReadyS1 r s) →
      (∀ s ≤ t, ∀ x y, x ≠ y → 2 ≤ dist (r.posAt s x) (r.posAt s y)) → G inst r Y a b (t + 1))
    (T : ℕ) (hinv : ∀ s < T, Inv r s) (hnr : ∀ s < T, ¬ ReadyS1 r s) :
    ∀ s ≤ T, G inst r Y a b s := by
  induction T with
  | zero =>
    intro s hs
    obtain rfl : s = 0 := Nat.le_zero.1 hs
    exact g_zero inst r d hadm Y a b
  | succ T ih =>
    have ih' := ih (fun s hs => hinv s (by omega)) (fun s hs => hnr s (by omega))
    intro s hs
    rcases Nat.lt_or_ge s (T + 1) with hlt | hge
    · exact ih' s (by omega)
    · obtain rfl : s = T + 1 := le_antisymm hs hge
      exact hstep T ih' (fun s hs => hnr s (by omega))
        (fun s hs => sep_of_inv r s (hinv s (by omega)))

/-! ## Witnesses the S1 *Look* pieces read off the clause (R1-R3) -/

/-- **Entrants from the S1 clause** (R1, #3689): only the ends show a colour of
`candFam ∪ pivFam`. -/
theorem g_ent {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {Y : ℝ}
    {a b : Fin k} {s : ℕ} (hG : G inst r Y a b s) :
    ∀ l, l ∉ ({a, b} : Finset (Fin k)) → colAt r s l ∉ candFam ∪ pivFam := by
  intro l hl
  have hla : l ≠ a := fun h => hl (by simp [h])
  have hlb : l ≠ b := fun h => hl (by simp [h])
  rcases ((hG l).1 hla hlb).1 with h | h <;> rw [h] <;> decide

/-- The S1 clause on the prefix gives the entrant clause for `{a, b}`. -/
theorem entrants_of_g {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {Y : ℝ}
    {a b : Fin k} {t : ℕ} (hG : ∀ s ≤ t, G inst r Y a b s) : Entrants r {a, b} t :=
  fun s hs => g_ent (hG s hs)

/-- **Local higher witness** (R2, #3524/#3527, `hpos`): every robot is at its start or strictly
above the topmost start line `Y`. -/
theorem g_hpos {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {Y : ℝ}
    {a b : Fin k} {s : ℕ} (hG : G inst r Y a b s) :
    ∀ x, r.posAt s x = inst.start x ∨ Y < r.posAt s x 1 := by
  intro x
  by_cases hx : x = a ∨ x = b
  · rcases (hG x).2 hx with ⟨-, hp, -⟩ | ⟨-, hy, hle, -⟩ | ⟨-, hy, -⟩
    · exact Or.inl hp
    · rcases lt_or_eq_of_le hy with h | h
      · exact Or.inr h
      · exact Or.inl (hle h.symm.le)
    · exact Or.inr (by linarith)
  · push Not at hx
    exact Or.inl ((hG x).1 hx.1 hx.2).2.1

/-- **Unmoved robots** (R2, `hls`): a robot other than the ends is at its start. -/
theorem g_unmoved {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {Y : ℝ}
    {a b : Fin k} {s : ℕ} (hG : G inst r Y a b s) (l : Fin k) (hla : l ≠ a) (hlb : l ≠ b) :
    r.posAt s l = inst.start l :=
  ((hG l).1 hla hlb).2.1

/-- **Top-line marks** (R3, #3526/#3528/#3529, `hcm`): a robot showing `cand` or `mid` is at its
start. -/
theorem g_hcm {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {Y : ℝ}
    {a b : Fin k} {s : ℕ} (hG : G inst r Y a b s) :
    ∀ x, (colAt r s x = cCand ∨ colAt r s x = cMid) → r.posAt s x = inst.start x := by
  intro x hx
  by_cases hab : x = a ∨ x = b
  · rcases (hG x).2 hab with ⟨-, hp, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩
    · exact hp
    · rcases hx with h | h <;> rw [h] at hc <;> exact absurd hc (by decide)
    · rcases hx with h | h <;> rw [h] at hc <;> rcases hc with hc | hc | hc <;>
        exact absurd hc (by decide)
  · push Not at hab
    exact ((hG x).1 hab.1 hab.2).2.1


/-! ## The first ready time: pending targets and stale *Compute*s (#3721, 13 Dec ruling) -/

/-- **A `pivot` output does not move** (rule level): every branch of `bRule` that outputs the
colour `pivot` keeps the robot at `p`. -/
theorem piv_rule_tgt (p : P) (col : Col) (O : Finset (P × Col))
    (h : (bRule p col O).1 = cPivot) : (bRule p col O).2 = p := by
  fin_cases col
  all_goals
    simp (config := {decide := true}) only [bRule, cOff, cHmove,
      cPivot, cExpanded, cVertex, cAlign1, cAlign2,
      ite_true, ite_false] at h ⊢
  all_goals first
    | rfl
    | (exact absurd h (by decide))
    | (split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold offRule interRule selectRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold candRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold hmoveRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold pivotRule at h ⊢
       split_ifs at h ⊢ <;> rfl)
    | (unfold prefreeRule at h ⊢
       split_ifs at h ⊢ <;> rfl)
    | (unfold freeRule at h ⊢
       split_ifs at h ⊢ <;> rfl)
    | (unfold expRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold expandedRule at h ⊢
       split_ifs at h ⊢ <;> rfl)
    | (unfold vertexRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold mvRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))

/-- The same in global coordinates (`gRule σ`, `σ = ±1`). -/
theorem piv_grule_tgt {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (col : Col) (O : Finset (P × Col))
    (h : (gRule σ p col O).1 = cPivot) : (gRule σ p col O).2 = p := by
  unfold gRule at h ⊢
  rw [piv_rule_tgt _ _ _ h]
  exact Bridge.fb_flip_flip hσ p

/-- **Pending target of a `pivot` robot**: a robot showing `pivot` that is moving targets its
current position (clause (b) of `ArrangedReady`, from the rule alone). -/
theorem piv_pending {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) :
    ∀ t l (y : P), colAt r t l = cPivot → (r.state t).phase l = .moving y → y = r.posAt t l := by
  intro t
  induction t with
  | zero =>
    intro l y _ h
    simp [Assemble.PlaneEvents.ERun.state] at h
  | succ t ih =>
    intro l y hc hph
    have hcol : colAt r (t + 1) l ≠ colAt r t l → r.ev t = .compute l := fun hne =>
      (EntryLook.el_col (r.state t) (r.adv t) (r.ev t) l hne).1
    rcases si_cases (r.state t) (r.adv t) (r.ev t) l (r.state (t + 1)) rfl with
      ⟨hc1, hp1⟩ | ⟨-, -, -, hp1⟩ | ⟨he, a, cf, hph0, hc1, hp1⟩ | ⟨y', q, he, hph0, hon, hc1, hp1⟩ |
        ⟨y', -, -, -, hp1⟩
    · have hpos : r.posAt (t + 1) l = r.posAt t l := by
        show ((r.state (t + 1)).conf l).1.1 = ((r.state t).conf l).1.1
        rw [hc1]
      have hcc : colAt r (t + 1) l = colAt r t l := by
        show ((r.state (t + 1)).conf l).1.2 = ((r.state t).conf l).1.2
        rw [hc1]
      rw [hpos]
      exact ih l y (hcc ▸ hc) (hp1 ▸ hph)
    · rw [hp1] at hph; cases hph
    · obtain ⟨hcf, σ, hσ, hcn, hpn⟩ := Bridge.compute_gRule inst r d hadm t l a cf he hph0
      have hpos : r.posAt (t + 1) l = r.posAt t l := hc1
      have hc' : (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 = cPivot := by
        rw [← hcn]; exact hc
      rw [hpn] at hph
      cases hph
      rw [piv_grule_tgt hσ _ _ _ hc', hcf, hpos]
    · have hcc : colAt r (t + 1) l = colAt r t l := by
        by_contra hne
        rw [hcol hne] at he
        cases he
      rw [hp1] at hph
      cases hph
      have hy := ih l y (hcc ▸ hc) hph0
      have hq : q ∈ segment ℝ (r.posAt t l) y := hon
      rw [← hy, segment_same] at hq
      have hpos : r.posAt (t + 1) l = q := hc1
      rw [hpos, Set.mem_singleton_iff.1 hq]
    · rw [hp1] at hph; cases hph

/-- **An `expansion` output does not move** (rule level): `pivotRule` and `expRule`, the only
rules that output `expansion`, keep the robot at `p` (`ExpStill` of the 15 Dec plan). -/
theorem exp_rule_tgt (p : P) (col : Col) (O : Finset (P × Col))
    (h : (bRule p col O).1 = cExpansion) : (bRule p col O).2 = p := by
  fin_cases col
  all_goals
    simp (config := {decide := true}) only [bRule, cOff, cHmove,
      cPivot, cExpanded, cVertex, cAlign1, cAlign2,
      ite_true, ite_false] at h ⊢
  all_goals first
    | rfl
    | (exact absurd h (by decide))
    | (split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold offRule interRule selectRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold candRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold hmoveRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold pivotRule at h ⊢
       split_ifs at h ⊢ <;> rfl)
    | (unfold prefreeRule at h ⊢
       split_ifs at h ⊢ <;> rfl)
    | (unfold freeRule at h ⊢
       split_ifs at h ⊢ <;> rfl)
    | (unfold expRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold expandedRule at h ⊢
       split_ifs at h ⊢ <;> rfl)
    | (unfold vertexRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold mvRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))

/-- The same in global coordinates (`gRule σ`, `σ = ±1`). -/
theorem exp_grule_tgt {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (col : Col) (O : Finset (P × Col))
    (h : (gRule σ p col O).1 = cExpansion) : (gRule σ p col O).2 = p := by
  unfold gRule at h ⊢
  rw [exp_rule_tgt _ _ _ h]
  exact Bridge.fb_flip_flip hσ p

/-- **`ExpStill`** (15 Dec plan, run level): a robot showing `expansion` that is moving targets its
current position, so an `expansion` pivot does not move (as `piv_pending`). -/
theorem exp_pending {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) :
    ∀ t l (y : P), colAt r t l = cExpansion → (r.state t).phase l = .moving y →
      y = r.posAt t l := by
  intro t
  induction t with
  | zero =>
    intro l y _ h
    simp [Assemble.PlaneEvents.ERun.state] at h
  | succ t ih =>
    intro l y hc hph
    have hcol : colAt r (t + 1) l ≠ colAt r t l → r.ev t = .compute l := fun hne =>
      (EntryLook.el_col (r.state t) (r.adv t) (r.ev t) l hne).1
    rcases si_cases (r.state t) (r.adv t) (r.ev t) l (r.state (t + 1)) rfl with
      ⟨hc1, hp1⟩ | ⟨-, -, -, hp1⟩ | ⟨he, a, cf, hph0, hc1, hp1⟩ | ⟨y', q, he, hph0, hon, hc1, hp1⟩ |
        ⟨y', -, -, -, hp1⟩
    · have hpos : r.posAt (t + 1) l = r.posAt t l := by
        show ((r.state (t + 1)).conf l).1.1 = ((r.state t).conf l).1.1
        rw [hc1]
      have hcc : colAt r (t + 1) l = colAt r t l := by
        show ((r.state (t + 1)).conf l).1.2 = ((r.state t).conf l).1.2
        rw [hc1]
      rw [hpos]
      exact ih l y (hcc ▸ hc) (hp1 ▸ hph)
    · rw [hp1] at hph; cases hph
    · obtain ⟨hcf, σ, hσ, hcn, hpn⟩ := Bridge.compute_gRule inst r d hadm t l a cf he hph0
      have hpos : r.posAt (t + 1) l = r.posAt t l := hc1
      have hc' : (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 = cExpansion := by
        rw [← hcn]; exact hc
      rw [hpn] at hph
      cases hph
      rw [exp_grule_tgt hσ _ _ _ hc', hcf, hpos]
    · have hcc : colAt r (t + 1) l = colAt r t l := by
        by_contra hne
        rw [hcol hne] at he
        cases he
      rw [hp1] at hph
      cases hph
      have hy := ih l y (hcc ▸ hc) hph0
      have hq : q ∈ segment ℝ (r.posAt t l) y := hon
      rw [← hy, segment_same] at hq
      have hpos : r.posAt (t + 1) l = q := hc1
      rw [hpos, Set.mem_singleton_iff.1 hq]
    · rw [hp1] at hph; cases hph

/-- An `off`/`mid` output keeps the robot in place (rule level). -/
theorem offmid_rule_tgt (p : P) (col : Col) (O : Finset (P × Col))
    (h : (bRule p col O).1 = cOff ∨ (bRule p col O).1 = cMid) : (bRule p col O).2 = p := by
  fin_cases col
  all_goals
    simp (config := {decide := true}) only [bRule, cOff, cHmove,
      cPivot, cExpanded, cVertex, cAlign1, cAlign2,
      ite_true, ite_false] at h ⊢
  all_goals first
    | rfl
    | (exact absurd h (by decide))
    | (split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold offRule interRule selectRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold candRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold hmoveRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold pivotRule at h ⊢
       split_ifs at h ⊢ <;> rfl)
    | (unfold prefreeRule at h ⊢
       split_ifs at h ⊢ <;> rfl)
    | (unfold freeRule at h ⊢
       split_ifs at h ⊢ <;> rfl)
    | (unfold expRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold expandedRule at h ⊢
       split_ifs at h ⊢ <;> rfl)
    | (unfold vertexRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))
    | (unfold mvRule at h ⊢
       split_ifs at h ⊢ <;> first | rfl | (dsimp only at h; exact absurd h (by decide)))

/-- The same in global coordinates. -/
theorem offmid_grule_tgt {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (col : Col)
    (O : Finset (P × Col))
    (h : (gRule σ p col O).1 = cOff ∨ (gRule σ p col O).1 = cMid) : (gRule σ p col O).2 = p := by
  unfold gRule at h ⊢
  rw [offmid_rule_tgt _ _ _ h]
  exact Bridge.fb_flip_flip hσ p

/-- **Pending target of an `off`/`mid` robot** (run level): its position. -/
theorem offmid_pending {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) :
    ∀ t l (y : P), (colAt r t l = cOff ∨ colAt r t l = cMid) →
      (r.state t).phase l = .moving y → y = r.posAt t l := by
  intro t
  induction t with
  | zero =>
    intro l y _ h
    simp [Assemble.PlaneEvents.ERun.state] at h
  | succ t ih =>
    intro l y hc hph
    have hcol : colAt r (t + 1) l ≠ colAt r t l → r.ev t = .compute l := fun hne =>
      (EntryLook.el_col (r.state t) (r.adv t) (r.ev t) l hne).1
    rcases si_cases (r.state t) (r.adv t) (r.ev t) l (r.state (t + 1)) rfl with
      ⟨hc1, hp1⟩ | ⟨-, -, -, hp1⟩ | ⟨he, a, cf, hph0, hc1, hp1⟩ | ⟨y', q, he, hph0, hon, hc1, hp1⟩ |
        ⟨y', -, -, -, hp1⟩
    · have hpos : r.posAt (t + 1) l = r.posAt t l := by
        show ((r.state (t + 1)).conf l).1.1 = ((r.state t).conf l).1.1
        rw [hc1]
      have hcc : colAt r (t + 1) l = colAt r t l := by
        show ((r.state (t + 1)).conf l).1.2 = ((r.state t).conf l).1.2
        rw [hc1]
      rw [hpos]
      exact ih l y (hcc ▸ hc) (hp1 ▸ hph)
    · rw [hp1] at hph; cases hph
    · obtain ⟨hcf, σ, hσ, hcn, hpn⟩ := Bridge.compute_gRule inst r d hadm t l a cf he hph0
      have hpos : r.posAt (t + 1) l = r.posAt t l := hc1
      have hc' : (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 = cOff ∨
          (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 = cMid := by
        rw [← hcn]; exact hc
      rw [hpn] at hph
      cases hph
      rw [offmid_grule_tgt hσ _ _ _ hc', hcf, hpos]
    · have hcc : colAt r (t + 1) l = colAt r t l := by
        by_contra hne
        rw [hcol hne] at he
        cases he
      rw [hp1] at hph
      cases hph
      have hy := ih l y (hcc ▸ hc) hph0
      have hq : q ∈ segment ℝ (r.posAt t l) y := hon
      rw [← hy, segment_same] at hq
      have hpos : r.posAt (t + 1) l = q := hc1
      rw [hpos, Set.mem_singleton_iff.1 hq]
    · rw [hp1] at hph; cases hph

/-- **Stale *Compute* of a leader** (rule level): a `pivot` whose view shows no higher pivot and
not two pivots on one line stays `pivot` at `p`. -/
theorem pivot_quiet (p : P) (O : Finset (P × Col)) (h1 : ¬ ((pivs O).card = 2 ∧ p 1 < pY O))
    (h2 : ¬ TwoPiv O) : bRule p cPivot O = (cPivot, p) := by
  simp (config := {decide := true}) only [bRule, cOff, cHmove,
    cPivot, ite_true, ite_false]
  unfold pivotRule
  simp only [h1, h2, not_false_eq_true, true_or, ite_true, ite_false]
  rfl

/-- **Stale *Compute* of a non-leader** (rule level): an `off`/`mid` robot whose view does not
show two pivots on one line above it, and whose output is not an entry, stays at `p` showing its
colour or `mid`. -/
theorem select_quiet (p : P) (col : Col) (O : Finset (P × Col)) (hc : col = cOff ∨ col = cMid)
    (h2 : ¬ (TwoPiv O ∧ p 1 < pY O)) (h : (bRule p col O).1 ∉ candFam ∪ pivFam) :
    (bRule p col O).2 = p ∧ ((bRule p col O).1 = col ∨ (bRule p col O).1 = cMid) := by
  have hb : bRule p col O = selectRule p col O := by
    unfold bRule offRule
    simp only [hc, h2, ite_true, ite_false]
  rw [hb] at h ⊢
  unfold selectRule markCol at h ⊢
  split_ifs at h ⊢ <;> first
    | exact ⟨rfl, Or.inl rfl⟩
    | exact ⟨rfl, Or.inr rfl⟩
    | (dsimp only at h; exact absurd (by decide) h)

/-- Clause (b) of `ArrangedReady` at any time at which `a`, `b` show `pivot` (in particular at
the first S1 ready time). -/
theorem ready_pending {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (a b : Fin k)
    (ha : colAt r t a = cPivot) (hb : colAt r t b = cPivot) :
    ∀ l, (l = a ∨ l = b) → ∀ y, (r.state t).phase l = .moving y → y = r.posAt t l := by
  rintro l (rfl | rfl) y hy
  · exact piv_pending inst r d hadm t l y ha hy
  · exact piv_pending inst r d hadm t l y hb hy

/-- **Weakened ready condition** (proposal, #3721): `ArrangedInv.ReadyAt` with its snapshot
clause (a) relaxed: a held snapshot either is of the ready form, or its *Compute* (either sign)
keeps the robot at its position, `a`, `b` showing `pivot` and the others `off`/`mid`.  At the
first S1 ready time clause (a) of `ReadyAt` can fail (stale *Look* of an `off` robot, finding of
#3721, 13 Dec), and `ReadyAt` need never hold later. -/
def ReadyW {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ : ℕ) : Prop :=
  (a ≠ b ∧ colAt r t₀ a = cPivot ∧ colAt r t₀ b = cPivot ∧ r.posAt t₀ a 1 = r.posAt t₀ b 1 ∧
    ∀ l, l ≠ a → l ≠ b →
      (colAt r t₀ l = cOff ∨ colAt r t₀ l = cMid) ∧ r.posAt t₀ l 1 + 8 < r.posAt t₀ a 1) ∧
  14 ≤ |r.posAt t₀ a 0 - r.posAt t₀ b 0| ∧
  (∀ l (a' : PlaneAdv k) (cf : Fin k → P × Col), (r.state t₀).phase l = .looked a' cf →
      ((cf a).2 = cPivot ∧ (cf b).2 = cPivot ∧ (cf a).1 1 = r.posAt t₀ a 1 ∧
        (cf b).1 1 = r.posAt t₀ a 1 ∧ ((l = a ∨ l = b) → (cf l).1 = r.posAt t₀ l) ∧
        ∀ m, m ≠ a → m ≠ b → (cf m).2 = cOff ∨ (cf m).2 = cMid) ∨
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
        (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).2 = (cf l).1 ∧
        ((l = a ∨ l = b) → (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 = cPivot) ∧
        (l ≠ a → l ≠ b → (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 = cOff ∨
          (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 = cMid)) ∧
  (∀ l, (l = a ∨ l = b) → ∀ y, (r.state t₀).phase l = .moving y → y = r.posAt t₀ l)

/-- `ReadyAt` gives `ReadyW`. -/
theorem readyW_of_readyAt {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (a b : Fin k) (t₀ : ℕ) (h : ArrangedInv.ReadyAt r a b t₀) : ReadyW r a b t₀ :=
  ⟨h.1, h.2.1, fun l a' cf hl => Or.inl (h.2.2.1 l a' cf hl), h.2.2.2⟩

open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv

/-- The current colour, not the age of the snapshot, determines stationarity:
all branches of the pivot rule have the same destination (§3.4–3.5). -/
theorem pivot_target {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    (t : ℕ) (i : Fin k) (hc : colAt r t i = cPivot) : tgt r t i = r.posAt t i := by
  cases h : (r.state t).phase i with
  | idle => simp [tgt, h]
  | moving y => simpa [tgt, h] using piv_pending inst r d hadm t i y hc h
  | looked a cf =>
    obtain ⟨hp, hcol, σ, hσ, ht⟩ := tgt_looked inst r d hadm t i a cf h
    have stay (p : P) (O : Finset (P × Col)) : (bRule p cPivot O).2 = p := by
      simp (config := {decide := true}) only [bRule, ite_true, ite_false]
      unfold pivotRule
      split_ifs <;> rfl
    rw [ht, hcol, hc]
    unfold gRule
    dsimp only
    rw [stay, Bridge.fb_flip_flip hσ, hp]

/-- Snapshot provenance from any cut of the run. A held Look either predates
the cut or was taken since it, with no intervening Compute by its owner. -/
theorem snap_since {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (t₀ t : ℕ) (ht : t₀ ≤ t) : SnapPart r t₀ t := by
  induction t, ht using Nat.le_induction with
  | base =>
    intro l a cf h
    exact Or.inr ⟨h, fun s hs hs' => by omega⟩
  | succ t ht ih =>
    intro l a cf h
    rcases EntryLook.el_step (r.state t) (r.adv t) (r.ev t) l a cf h with
      ⟨hprev, _⟩ | ⟨he, hi, _, hcf, _⟩
    · have hne : r.ev t ≠ .compute l := by
        intro he
        change ((r.state t).run _ _ (r.adv t) (r.ev t)).phase l = _ at h
        rw [he] at h
        simp only [Assemble.PlaneEvents.EState.run, hprev, Function.update_self] at h
        cases h
      rcases ih l a cf hprev with ⟨m, hm, hmt, he, hi, hv, hn⟩ | ⟨h0, hn⟩
      · refine Or.inl ⟨m, hm, by omega, he, hi, hv, ?_⟩
        intro s hs hs'
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hs') with hlt | rfl
        · exact hn s hs hlt
        · exact hne
      · refine Or.inr ⟨h0, ?_⟩
        intro s hs hs'
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hs') with hlt | rfl
        · exact hn s hs hlt
        · exact hne
    · exact Or.inl ⟨t, ht, by omega, he, hi, hcf, fun s hs hs' => by omega⟩

/-- The weak cut is fixed throughout the arranged phase. -/
def ArrInvW {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (a b : Fin k) (t₀ t : ℕ) : Prop := ReadyW r a b t₀ ∧ ArrInv r a b t₀ t

/-- Initialization at a weak cut (§3.3). Neither pivot uniqueness over the
run nor freshness of a pending Look is needed. -/
theorem arr_init_w {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (t : ℕ) (hw : ReadyW r a b t) : ArrInvW r a b t t := by
  obtain ⟨_, ha, hb, hy, hr⟩ := hw.1
  have hg := hw.2.1
  have nz : r.posAt t a 0 - r.posAt t b 0 ≠ 0 := by
    intro h
    rw [h, abs_zero] at hg
    norm_num at hg
  have colors (l : Fin k) : colAt r t l = cPivot ∨ colAt r t l = cOff ∨ colAt r t l = cMid := by
    by_cases x : l = a
    · exact Or.inl (x.symm ▸ ha)
    by_cases y : l = b
    · exact Or.inl (y.symm ▸ hb)
    exact Or.inr (hr l x y).1
  have low (l : Fin k) (h : colAt r t l = cOff ∨ colAt r t l = cMid) :
      r.posAt t l 1 + 8 < lpY r a t := by
    have ne : colAt r t l ≠ cPivot := by rcases h with h | h <;> rw [h] <;> decide
    exact (hr l (fun e => ne (e.symm ▸ ha)) (fun e => ne (e.symm ▸ hb))).2
  have forbidden (l : Fin k) (c : Col) (hc : c ≠ cPivot ∧ c ≠ cOff ∧ c ≠ cMid) :
      colAt r t l ≠ c := by
    intro e
    have h := colors l
    rw [e] at h
    exact h.elim hc.1 (fun x => x.elim hc.2.1 hc.2.2)
  refine ⟨hw, le_rfl, ?_, ?_, ?_, ?_, snap_since r t t le_rfl, ?_⟩
  · refine ⟨?_, ?_, rfl, hy.symm, mul_self_pos.mpr nz, hg, ?_, ?_⟩
    · rw [ha]; decide
    · rw [hb]; decide
    · rw [pivot_target inst r d hadm t a ha]; rfl
    · rw [pivot_target inst r d hadm t b hb]; exact hy.symm
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro l x y
      rcases (hr l x y).1 with h | h <;> rw [h] <;> decide
    · rintro l (h | h | h | h | h)
      · linarith [low l (Or.inl h)]
      · linarith [low l (Or.inr h)]
      · exact (forbidden l cAlign1 (by decide) h).elim
      · exact (forbidden l cAlign2 (by decide) h).elim
      · exact (forbidden l cAlign1o (by decide) h).elim
    · intro l h
      rcases colors l with e | e | e <;> rw [e] at h <;> exact absurd h (by decide)
    · intro _ _ l h
      exact (forbidden l cVertex (by decide) h).elim
  · refine ⟨fun l h => Or.inl (low l h), ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ⟨Or.inl ha, Or.inl hb⟩⟩
    · rintro l (h | h | h)
      · exact (forbidden l cAlign1 (by decide) h).elim
      · exact (forbidden l cAlign2 (by decide) h).elim
      · exact (forbidden l cAlign1o (by decide) h).elim
    · exact fun l h => (forbidden l cAlign2 (by decide) h).elim
    · exact fun l h => (forbidden l cMv1 (by decide) h).elim
    · exact fun l h => (forbidden l cMv2 (by decide) h).elim
    · exact fun l h => (forbidden l cMv3 (by decide) h).elim
    · exact fun l h => (forbidden l cMv4 (by decide) h).elim
  · intro h
    rw [ha, hb] at h
    exact absurd h (by decide)
  · intro s i hs he
    omega

/-- A two-pivot view before the first ready cut contradicts the S1 prefix:
its two distinct entries must be the two ends, both at the same height. -/
theorem g_no_two {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {Y : ℝ} {a b : Fin k} {s : ℕ} (hg : G inst r Y a b s)
    (htop : ∀ i, inst.start i 1 ≤ Y) (hn : ¬ ReadyS1 r s) (i : Fin k) (σ : ℝ) :
    ¬ TwoPiv ((viewAt r s i).image (fun x => (flipX σ x.1, x.2))) := by
  let O := (viewAt r s i).image (fun x => (flipX σ x.1, x.2))
  intro h
  have hc : (pivs O).card = 2 := h.1
  have ne : (pivs O).Nonempty := Finset.card_pos.mp (by omega)
  have he : pyMin O = pY O := h.2
  unfold pyMin pY at he
  rw [dite_eq_left ne, dite_eq_left ne] at he
  have entry (x : P × Col) (hx : x ∈ pivs O) :
      ∃ j, (j = a ∨ j = b) ∧ colAt r s j = cPivot ∧ Y + 8 < r.posAt s j 1 ∧
        x = (flipX σ (r.posAt s j), colAt r s j) := by
    obtain ⟨ho, hp⟩ := Finset.mem_filter.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨j, _, rfl⟩ := (Bridge.fb_mem_gviewF _ _ _).mp hv
    change colAt r s j ∈ pivFam at hp
    have hj : j = a ∨ j = b := by
      by_contra h'
      push Not at h'
      rcases ((hg j).1 h'.1 h'.2).1 with e | e <;> rw [e] at hp <;> exact absurd hp (by decide)
    refine ⟨j, hj, ?_⟩
    rcases (hg j).2 hj with ⟨e | e, _⟩ | ⟨e, _⟩ | ⟨e | e | e, hgt, _⟩
    all_goals first | exact ⟨e, hgt, rfl⟩ | (rw [e] at hp; exact absurd hp (by decide))
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (show 1 < (pivs O).card by omega)
  obtain ⟨j, hj, cj, yj, rfl⟩ := entry x hx
  obtain ⟨l, hl, cl, _, rfl⟩ := entry y hy
  have hjl : j ≠ l := by intro e; subst l; exact hxy rfl
  have eq (x : P × Col) (h : x ∈ pivs O) : x.1 1 = (pivs O).sup' ne (fun z => z.1 1) := by
    apply le_antisymm (Finset.le_sup' (fun z : P × Col => z.1 1) h)
    rw [← he]
    exact Finset.inf'_le _ h
  apply hn
  refine ⟨j, l, hjl, cj, cl, (eq _ hx).trans (eq _ hy).symm, ?_⟩
  intro m hm hn'
  have hma : m ≠ a := by rcases hj with rfl | rfl <;> rcases hl with h | h <;> grind
  have hmb : m ≠ b := by rcases hj with h | h <;> rcases hl with g | g <;> grind
  have hne := (hg m).1 hma hmb
  refine ⟨hne.1, ?_⟩
  rw [hne.2.1]
  linarith [htop m]

/-- Horizontal displacement dominates the distance to any observed neighbour.
In particular at centre distance at least two it gives a gap of at least
fourteen from that neighbour's observed position, independently of sign. -/
theorem hDest_clearance (p : P) (O : Finset (P × Col)) (x : P × Col)
    (hx : x ∈ oth p O) (hsep : 2 ≤ dist x.1 p) (hdx : |x.1 0 - p 0| ≤ dist x.1 p) :
    14 ≤ |hDest p O 0 - x.1 0| := by
  have hle : hl2Y p O ≤ p 1 := by
    unfold hl2Y
    split
    · exact Finset.sup'_le _ _ (fun v hv => (Finset.mem_filter.mp hv).2.le)
    · exact le_rfl
  have hf : dist x.1 p ≤ farD p O := by
    unfold farD
    rw [dite_eq_left (show (oth p O).Nonempty from ⟨x,hx⟩)]
    exact Finset.le_sup' (fun v : P × Col => dist v.1 p) hx
  have hn : (1 : ℝ) ≤ ((oth p O).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (show (oth p O).Nonempty from ⟨x,hx⟩)
  have hc := Nat.le_ceil (farD p O + (p 1 - hl2Y p O))
  have hm : 8 * dist x.1 p ≤
      8 * ((oth p O).card : ℝ) * (⌈farD p O + (p 1 - hl2Y p O)⌉₊ : ℝ) := by
    exact mul_le_mul (by linarith) (by linarith) (dist_nonneg) (by positivity)
  change 14 ≤ |p 0 + hSide p O * _ - x.1 0|
  have hs : hSide p O = 1 ∨ hSide p O = -1 := by
    unfold hSide
    split_ifs <;> simp
  rcases abs_le.mp hdx with ⟨h1,h2⟩
  rcases hs with h | h
  · rw [h, one_mul]; exact le_trans (by linarith) (le_abs_self _)
  · rw [h, neg_one_mul]; exact le_trans (by linarith) (neg_le_abs _)

private theorem local_height (z : P) (V : Finset (P × Col)) (c : Col) (hc : c ∈ qFam) :
    z 1 ≤ (bRule z c V).2 1 := by
    have he : c = cHmove ∨ c = cAmove ∨ c = cPivot ∨ c = cPrefree ∨ c = cFree ∨ c = cExpansion ∨
        c = cPemove ∨ c = cExpanded := by revert hc; revert c; decide
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp (config := {decide := true}) only [bRule, ite_true, ite_false]
    · unfold hmoveRule
      split
      · rename_i h
        split
        · obtain ⟨v,hv⟩ := h
          exact le_trans (Finset.mem_filter.mp hv).2.2.le (Finset.le_sup' (fun x : P × Col => x.1 1) hv)
        · exact le_rfl
      · split_ifs <;> exact le_rfl
    · exact le_rfl
    · unfold pivotRule; split_ifs <;> exact le_rfl
    · unfold prefreeRule; split_ifs <;> exact le_rfl
    · unfold freeRule; split_ifs <;> exact le_rfl
    · unfold expRule; split_ifs <;> exact le_rfl
    · exact le_rfl
    · unfold expandedRule; split_ifs <;> exact le_rfl

/-- Once a pivot has appeared its subsequent destinations never lower it. -/
theorem q_height (σ : ℝ) (p : P) (c : Col) (O : Finset (P × Col)) (hc : c ∈ qFam) :
    p 1 ≤ (gRule σ p c O).2 1 := by
  have flip_y (v : P) : flipX σ v 1 = v 1 := rfl
  unfold gRule
  dsimp only
  rw [flip_y]
  have h := local_height (flipX σ p) (O.image (fun x => (flipX σ x.1, x.2))) c hc
  rw [flip_y] at h
  exact h
/-- Prefix height bound, including partial progress on a reserved segment. -/
theorem pivot_height {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    (s : ℕ) (i : Fin k) (hc : colAt r s i = cPivot) (t : ℕ) (ht : s ≤ t) :
    r.posAt s i 1 ≤ r.posAt t i 1 ∧
      ∀ y : P, (r.state t).phase i = .moving y → r.posAt s i 1 ≤ y 1 := by
  induction t, ht using Nat.le_induction with
  | base =>
    refine ⟨le_rfl, fun y hy => ?_⟩
    rw [piv_pending inst r d hadm s i y hc hy]
  | succ t ht ih =>
    rcases si_cases (r.state t) (r.adv t) (r.ev t) i (r.state (t+1)) rfl with
      ⟨hc1, hp1⟩ | ⟨-, -, hc1, hp1⟩ | ⟨he, a, cf, hph0, hc1, hp1⟩ | ⟨y', q, he, hph0, hon, hc1, hp1⟩ |
        ⟨y', -, hph0, hc1, hp1⟩
    · have e : r.posAt (t+1) i = r.posAt t i := congrArg (fun x => x.1.1) hc1
      rw [e, hp1]; exact ih
    · have e : r.posAt (t+1) i = r.posAt t i := congrArg (fun x => x.1.1) hc1
      rw [e, hp1]; exact ⟨ih.1, by intro y h; cases h⟩
    · have e : r.posAt (t+1) i = r.posAt t i := hc1
      obtain ⟨hp, σ, _, _, hm⟩ := Bridge.compute_gRule inst r d hadm t i a cf he hph0
      have hcol : (cf i).2 = colAt r t i := congrArg Prod.snd (si_looked r t i a cf hph0).2
      have hq := q_stay inst r d hadm s i (by rw [hc]; decide) t ht
      rw [e, hm]
      refine ⟨ih.1, ?_⟩
      intro y hy
      cases hy
      rw [hp, hcol]
      exact ih.1.trans (q_height _ _ _ _ hq)
    · have e : r.posAt (t+1) i = q := hc1
      rw [e, hp1]
      refine ⟨?_, fun y hy => ih.2 y (by cases hy; exact hph0)⟩
      have hseg : q ∈ segment ℝ (r.posAt t i) y' := hon
      obtain ⟨u,v,hu,hv,hs,rfl⟩ := hseg
      change P at y'
      change _ ≤ u * r.posAt t i 1 + v * y' 1
      have hsum := add_le_add (mul_le_mul_of_nonneg_left ih.1 hu)
        (mul_le_mul_of_nonneg_left (ih.2 y' hph0) hv)
      rw [← add_mul, hs, one_mul] at hsum
      exact hsum
    · have e : r.posAt (t+1) i = y' := hc1
      rw [e, hp1]; exact ⟨ih.2 y' hph0, by intro y h; cases h⟩

/-- **No entry from a held snapshot** (U1, #3811/#3815 findings; third `Win` extension): no
`off`/`mid` robot holds a snapshot whose rule (either sign) outputs a colour of
`candFam ∪ pivFam` (e.g. the branch-4 vertical move to `aboveY`). -/
def HeldNoEntry {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) : Prop :=
  ∀ l (a' : PlaneAdv k) (cf : Fin k → P × Col), (r.state t).phase l = .looked a' cf →
    (colAt r t l = cOff ∨ colAt r t l = cMid) → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 ∉ candFam ∪ pivFam

/-- `HeldNoEntry` at `t` from `NoEntryRule` up to `t - 1` (every held snapshot was taken at an
earlier idle *Look*, `snap_prefix`), when `a`, `b` show pivot colours at `t`. -/
theorem heldNoEntry_of_rule {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (a b : Fin k) (t : ℕ) (ha : colAt r t a ∈ pivFam) (hb : colAt r t b ∈ pivFam)
    (hno : NoEntryRule r {a, b} (t - 1)) : HeldNoEntry r t := by
  intro l a' cf h hc σ hσ
  have hla : l ≠ a := by
    rintro rfl
    rcases hc with e | e <;> rw [e] at ha <;> exact absurd ha (by decide)
  have hlb : l ≠ b := by
    rintro rfl
    rcases hc with e | e <;> rw [e] at hb <;> exact absurd hb (by decide)
  obtain ⟨m, hm, hev, hidle, -, rfl, hcm, -⟩ :=
    snap_prefix r (fun _ => True) t l a' cf (fun _ _ => trivial) h
  have hc' : colAt r m l = cOff ∨ colAt r m l = cMid := by rw [← hcm]; exact hc
  have hne : colAt r m l ∉ candFam ∪ pivFam := by rcases hc' with e | e <;> rw [e] <;> decide
  change (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).1 ∉ _
  exact hno m (by omega) l (by simp [hla, hlb]) hev hidle hne σ hσ

/-- **Clean cut, alignment part**: at `t` no `off`/`mid` robot holds a snapshot whose rule (either
sign) outputs `align1` or `move1`. -/
def CutAlign {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) : Prop :=
  ∀ l (a' : PlaneAdv k) (cf : Fin k → P × Col), (r.state t).phase l = .looked a' cf →
    (colAt r t l = cOff ∨ colAt r t l = cMid) → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 ∉ ({cAlign1, cMv1, cAlign1o} : Finset Col)

/-- **Quiet cut** (fifth extension, 16 Dec ruling, #3995 gap 3): every snapshot held at `t` is
quiet in both signs: its rule keeps the robot in place, and a `pivot` snapshot outputs `pivot`.
This is branch 2 of `ReadyW` clause (c), which `readyW_cut` proves for every held snapshot;
`ReadyW` itself is unchanged (its clause (c) is destructured by `PhaseCertArrPiv`, `PhaseCertArrExp`). -/
def CutQuiet {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) : Prop :=
  ∀ l (a' : PlaneAdv k) (cf : Fin k → P × Col), (r.state t).phase l = .looked a' cf →
    ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).2 = (cf l).1 ∧
      ((cf l).2 = cPivot → (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 = cPivot)

/-- **Clean cut** (15 Dec; third extension: also `HeldNoEntry`; fifth extension: also `CutQuiet`):
no held `off`/`mid` snapshot outputs `align1`, `move1` or a colour of `candFam ∪ pivFam`, and
every held snapshot is quiet. -/
def CutClean {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) : Prop :=
  CutAlign r t ∧ HeldNoEntry r t ∧ CutQuiet r t

/-- `selectRule` never outputs `align1` or `move1`. -/
theorem select_not_align (p : P) (col : Col) (O : Finset (P × Col))
    (hc : col = cOff ∨ col = cMid) :
    (selectRule p col O).1 ∉ ({cAlign1, cMv1, cAlign1o} : Finset Col) := by
  rcases hc with rfl | rfl <;> unfold selectRule markCol <;> split_ifs <;> (dsimp only; decide)

/-- Without a two-pivot view an `off`/`mid` robot follows `selectRule`. -/
theorem b_off_eq (p : P) (col : Col) (O : Finset (P × Col)) (hc : col = cOff ∨ col = cMid)
    (hT : ¬ TwoPiv O) : bRule p col O = selectRule p col O := by
  exact MobilityMatters.Survey.MutualVisibility.Shared.b_off p col O hc hT

/-- **The cut is clean (alignment part)** when no robot had a two-pivot view before it
(`readyW_cut`'s `single`). -/
theorem cutAlign_of_single {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (single : ∀ m < t, ∀ i σ, ¬ TwoPiv ((viewAt r m i).image (fun x => (flipX σ x.1, x.2)))) :
    CutAlign r t := by
  intro l adv cf h hc σ _
  obtain ⟨m, hm, -, -, -, rfl, hcm, -⟩ :=
    snap_prefix r (fun _ => True) t l adv cf (fun _ _ => trivial) h
  have hc' : colAt r m l = cOff ∨ colAt r m l = cMid := by rw [← hcm]; exact hc
  change (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).1 ∉ _
  unfold gRule
  rw [b_off_eq _ _ _ hc' (single m hm l σ)]
  exact select_not_align _ _ _ hc'

/-- Both cases use the same first-cut argument. Before the cut all pivot
colours are plain pivots, no Look sees an aligned pair, and a non-leader
cannot enter. The horizontal trace must separately supply the gap. -/
theorem readyW_cut {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (t : ℕ) (hab : a ≠ b) (ha : colAt r t a = cPivot)
    (hb : colAt r t b = cPivot) (hy : r.posAt t a 1 = r.posAt t b 1)
    (hr : ∀ l, l ≠ a → l ≠ b → (colAt r t l = cOff ∨ colAt r t l = cMid) ∧
      r.posAt t l 1 + 8 < r.posAt t a 1)
    (gap : 14 ≤ |r.posAt t a 0 - r.posAt t b 0|)
    (plain : ∀ m < t, ∀ j, colAt r m j ∈ pivFam → colAt r m j = cPivot)
    (single : ∀ m < t, ∀ i σ, ¬ TwoPiv ((viewAt r m i).image (fun x => (flipX σ x.1, x.2))))
    (safe : NoEntryRule r {a,b} (t-1)) : ReadyW r a b t ∧ CutClean r t := by
  have key : ∀ i (adv : PlaneAdv k) (cf : Fin k → P × Col), (r.state t).phase i = .looked adv cf →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
        (gRule σ (cf i).1 (cf i).2 (gviewF cf i)).2 = (cf i).1 ∧
        ((i = a ∨ i = b) → (gRule σ (cf i).1 (cf i).2 (gviewF cf i)).1 = cPivot) ∧
        (i ≠ a → i ≠ b → (gRule σ (cf i).1 (cf i).2 (gviewF cf i)).1 = cOff ∨
          (gRule σ (cf i).1 (cf i).2 (gviewF cf i)).1 = cMid) := by
    intro i adv cf h σ hσ
    obtain ⟨m,hm,hl,hi,_,rfl,hc,_⟩ :=
      snap_prefix r (fun _ => True) t i adv cf (fun _ _ => trivial) h
    have pos : r.posAt m i = r.posAt t i := congrArg Prod.fst (si_looked r t i adv _ h).2
    let O := (viewAt r m i).image (fun x => (flipX σ x.1, x.2))
    let p := flipX σ (r.posAt m i)
    have no := single m hm i σ
    change ¬ TwoPiv O at no
    change (gRule σ (r.posAt m i) (colAt r m i) (viewAt r m i)).2 = r.posAt m i ∧ _
    by_cases leader : i = a ∨ i = b
    · have ci : colAt r m i = cPivot := by rw [← hc]; rcases leader with rfl | rfl <;> assumption
      have H : r.posAt t i 1 = r.posAt t a 1 := by rcases leader with rfl | rfl; exact rfl; exact hy.symm
      have hn : ¬ ((pivs O).card = 2 ∧ p 1 < pY O) := by
        rintro ⟨card,gt⟩
        have ne : (pivs O).Nonempty := Finset.card_pos.mp (by omega)
        apply (not_le.mpr gt)
        unfold pY
        rw [dite_eq_left ne]
        apply Finset.sup'_le
        intro x hx
        obtain ⟨ho,hp⟩ := Finset.mem_filter.mp hx
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ho
        obtain ⟨j,_,rfl⟩ := (Bridge.fb_mem_gviewF _ _ _).mp hv
        have hj := (pivot_height inst r d hadm m j (plain m hm j hp) t hm.le).1
        change r.posAt m j 1 ≤ r.posAt m i 1
        rw [pos,H]
        by_cases e : j = a
        · subst j; exact hj
        by_cases f : j = b
        · subst j; rw [hy]; exact hj
        linarith [(hr j e f).2]
      have out : gRule σ (r.posAt m i) (colAt r m i) (viewAt r m i) = (cPivot,r.posAt m i) := by
        rw [ci]
        change ((bRule p cPivot O).1, flipX σ (bRule p cPivot O).2) = _
        rw [pivot_quiet p O hn no]
        exact Prod.ext rfl (Bridge.fb_flip_flip hσ _)
      refine ⟨congrArg Prod.snd out, fun _ => congrArg Prod.fst out, ?_⟩
      intro x y
      exact (leader.elim x y).elim
    · push Not at leader
      have c := (hr i leader.1 leader.2).1
      rw [hc] at c
      have hne : colAt r m i ∉ candFam ∪ pivFam := by
        rcases c with e | e <;> rw [e] <;> decide
      have s := safe m (by omega) i (by simp [leader.1,leader.2]) hl hi hne σ hσ
      obtain ⟨dest,cl⟩ := select_quiet p (colAt r m i) O c (fun e => no e.1) s
      refine ⟨?_,fun e => (e.elim leader.1 leader.2).elim,fun _ _ => ?_⟩
      · change flipX σ (bRule p (colAt r m i) O).2 = _
        rw [dest]
        exact Bridge.fb_flip_flip hσ _
      · change (bRule p (colAt r m i) O).1 = cOff ∨ (bRule p (colAt r m i) O).1 = cMid
        exact cl.elim (fun e => e.symm ▸ c) Or.inr
  refine ⟨⟨⟨hab,ha,hb,hy,hr⟩,gap,fun i adv cf h => Or.inr (key i adv cf h),
    ready_pending inst r d hadm t a b ha hb⟩, cutAlign_of_single r t single,
    heldNoEntry_of_rule r a b t (by rw [ha]; decide) (by rw [hb]; decide) safe, ?_⟩
  intro l adv cf h σ hσ
  obtain ⟨k1, k2, -⟩ := key l adv cf h σ hσ
  refine ⟨k1, fun hp => ?_⟩
  by_cases hl : l = a ∨ l = b
  · exact k2 hl
  · push Not at hl
    exfalso
    obtain ⟨m,-,-,-,-,rfl,hc,-⟩ :=
      snap_prefix r (fun _ => True) t l adv cf (fun _ _ => trivial) h
    have c := (hr l hl.1 hl.2).1
    rw [hc] at c
    change colAt r m l = cPivot at hp
    rcases c with e | e <;> rw [e] at hp <;> exact absurd hp (by decide)

/-- S1 cut specialized to the two ends. The missing horizontal trace
and non-entry proof are explicit premises, not consequences of separation. -/
theorem first_s1_readyW {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (t : ℕ) (hab : a ≠ b) (ha : colAt r t a = cPivot)
    (hb : colAt r t b = cPivot) (hy : r.posAt t a 1 = r.posAt t b 1)
    (hr : ∀ l, l ≠ a → l ≠ b → (colAt r t l = cOff ∨ colAt r t l = cMid) ∧
      r.posAt t l 1 + 8 < r.posAt t a 1)
    (gap : 14 ≤ |r.posAt t a 0 - r.posAt t b 0|)
    (Y : ℝ) (htop : ∀ i, inst.start i 1 ≤ Y)
    (hg : ∀ m < t, G inst r Y a b m) (first : ∀ m < t, ¬ ReadyS1 r m)
    (safe : NoEntryRule r {a,b} (t-1)) : ReadyW r a b t ∧ CutClean r t := by
  refine readyW_cut inst r d hadm a b t hab ha hb hy hr gap ?_
    (fun m hm => g_no_two (hg m hm) htop (first m hm)) safe
  intro m hm j hp
  by_cases e : j = a ∨ j = b
  · rcases ((hg m hm) j).2 e with ⟨c | c, _⟩ | ⟨c, _⟩ | ⟨c | c | c, _⟩
    all_goals first | exact c | (rw [c] at hp; exact absurd hp (by decide))
  · push Not at e
    rcases (((hg m hm) j).1 e.1 e.2).1 with c | c <;> rw [c] at hp <;> exact absurd hp (by decide)

/-- Expansion entry guard of §3.5. -/
def LockedView (O : Finset (P × Col)) : Prop :=
  TwoPiv O ∧ (lowS O).Nonempty ∧ NoMoving O ∧ ¬ FreeS O 1 ∧ ¬ FreeS O (-1)

/-- Entry from a pivot is possible only at a locked view. -/
theorem expansion_guard (p : P) (c : Col) (O : Finset (P × Col))
    (hc : c ∈ pivFam) (hn : c ≠ cExpansion) (h : (bRule p c O).1 = cExpansion) :
    c = cPivot ∧ LockedView O := by
  have cases' : c = cPivot ∨ c = cPrefree ∨ c = cFree ∨ c = cPemove ∨ c = cExpanded := by
    clear h; revert hn hc c; decide
  rcases cases' with rfl | rfl | rfl | rfl | rfl
  all_goals simp (config := {decide := true}) only [bRule, ite_true, ite_false] at h
  · unfold pivotRule at h
    split_ifs at h <;> try (dsimp only at h; exact absurd h (by decide))
    rename_i _ hlow _ hlock
    push Not at hlow
    exact ⟨rfl, hlow.1, hlow.2, hlock⟩
  · unfold prefreeRule at h; split at h <;> dsimp only at h <;> exact absurd h (by decide)
  · unfold freeRule at h; split at h <;> dsimp only at h <;> exact absurd h (by decide)
  · unfold expandedRule at h; split at h <;> dsimp only at h <;> exact absurd h (by decide)

/-- A current expansion has a specific initiating Look, even if the owner
has computed repeatedly since entering the expansion colour. -/
theorem expansion_origin {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    (i : Fin k) (t₀ t : ℕ) (ht : t₀ ≤ t) (hc : colAt r t₀ i = cPivot)
    (hp : ∀ u, t₀ ≤ u → u ≤ t → colAt r u i ∈ pivFam)
    (hex : colAt r t i = cExpansion) :
    ∃ m s σ, m < s ∧ t₀ ≤ s ∧ s < t ∧ r.ev m = .look i ∧ (r.state m).phase i = .idle ∧
      r.ev s = .compute i ∧ (∀ v, m < v → v < s → r.ev v ≠ .compute i) ∧ colAt r m i = cPivot ∧ (σ = 1 ∨ σ = -1) ∧
      LockedView ((viewAt r m i).image (fun x => (flipX σ x.1, x.2))) ∧
      ∀ u, s < u → u ≤ t → colAt r u i = cExpansion := by
  induction t, ht using Nat.le_induction with
  | base => rw [hc] at hex; exact absurd hex (by decide)
  | succ t ht ih =>
    by_cases he : colAt r t i = cExpansion
    · obtain ⟨m,s,σ,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ :=
        ih (fun u hu hu' => hp u hu (by omega)) he
      refine ⟨m,s,σ,h1,h2,by omega,h4,h5,h6,h7,h8,h9,h10,?_⟩
      intro u hu hut
      rcases Nat.lt_or_eq_of_le hut with h | rfl
      · exact h11 u hu (by omega)
      · exact hex
    have hne : colAt r (t+1) i ≠ colAt r t i := by rw [hex]; exact Ne.symm he
    obtain ⟨hcomp,adv,cf,hlook⟩ := EntryLook.el_col (r.state t) (r.adv t) (r.ev t) i hne
    obtain ⟨_,σ,hσ,out,_⟩ := Bridge.compute_gRule inst r d hadm t i adv cf hcomp hlook
    have hcol : (cf i).2 = colAt r t i := congrArg Prod.snd (si_looked r t i adv cf hlook).2
    rcases snap_since r 0 t (Nat.zero_le t) i adv cf hlook with
      ⟨m,_,hm,hl,hi,hcf,hn⟩ | ⟨h0,_⟩
    · have hc' : colAt r m i = colAt r t i := by rw [hcf] at hcol; exact hcol
      rw [hcf] at out
      obtain ⟨cp,guard⟩ := expansion_guard (flipX σ (r.posAt m i)) (colAt r m i)
        ((viewAt r m i).image (fun x => (flipX σ x.1, x.2)))
        (hc'.symm ▸ hp t ht (by omega)) (by rw [hc']; exact he) (out.symm.trans hex)
      exact ⟨m,t,σ,hm,ht,by omega,hl,hi,hcomp,hn,cp,hσ,guard,
        fun u hu hut => by rw [show u = t+1 by omega]; exact hex⟩
    · simp [Assemble.PlaneEvents.ERun.state] at h0

/-- Robots still awaiting a dodge may perform either alignment stage. -/
def waitingCol : Finset Col := {cOff,cMid,cAlign1,cAlign2,cAlign1o}

/-- The only exit from these four colours to another intermediate or
placed colour is the first dodging move. -/
theorem waiting_exit (p : P) (c : Col) (O : Finset (P × Col))
    (hc : c ∈ waitingCol) (hr : (bRule p c O).1 ∈ restFam)
    (h : (bRule p c O).1 ∉ waitingCol) : (bRule p c O).1 = cMv1 := by
  have he : c = cOff ∨ c = cMid ∨ c = cAlign1 ∨ c = cAlign2 ∨ c = cAlign1o := by
    clear h hr; revert hc c; decide
  rcases he with rfl | rfl | rfl | rfl | rfl
  all_goals simp (config := {decide := true}) only [bRule, ite_true, ite_false] at h hr ⊢
  all_goals try unfold offRule interRule selectRule markCol at h hr ⊢
  all_goals split_ifs at h hr ⊢ <;> first
    | rfl
    | (dsimp only at h; exact absurd (by decide) h)
    | (dsimp only at hr; exact absurd hr (by decide))

private theorem global_exit (σ : ℝ) (p : P) (c : Col) (O : Finset (P × Col))
    (hc : c ∈ waitingCol) (hr : (gRule σ p c O).1 ∈ restFam)
    (h : (gRule σ p c O).1 ∉ waitingCol) : (gRule σ p c O).1 = cMv1 :=
  by
    simp only [gRule] at hr h ⊢
    exact waiting_exit _ _ _ hc hr h

/-- Reduce the history obligation to excluding the first dodge, rather
than reasoning separately about alignment, motion and placement. -/
theorem waiting_until_dodge {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    (i : Fin k) (s t : ℕ) (ht : s ≤ t) (hc : colAt r s i ∈ waitingCol)
    (hr : ∀ u, s ≤ u → u ≤ t → colAt r u i ∈ restFam)
    (hn : ∀ u, s < u → u ≤ t → colAt r u i ≠ cMv1) : colAt r t i ∈ waitingCol := by
  induction t, ht using Nat.le_induction with
  | base => exact hc
  | succ t ht ih =>
    have prev := ih (fun u a b => hr u a (by omega)) (fun u a b => hn u a (by omega))
    by_contra h
    have ne : colAt r (t+1) i ≠ colAt r t i := by intro e; rw [e] at h; exact h prev
    obtain ⟨m,_,_,_,hcm,σ,_,out⟩ := EntryLook.entry_look inst r d hadm t i ne
    have hrest := hr (t+1) (by omega) le_rfl
    apply hn (t+1) (by omega) le_rfl
    rw [out] at hrest h ⊢
    exact global_exit σ (r.posAt m i) (colAt r m i)
      (gviewF (fun j => (r.posAt m j, colAt r m j)) i) (by rw [hcm]; exact prev) hrest h

/-- At the initiating Look some non-leader is still waiting. This only
uses visibility in one direction: a seen point has a physical owner. -/
theorem locked_waiter {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {a b : Fin k} {t₀ m : ℕ} (arr : ArrInv r a b t₀ m) (i : Fin k) (σ : ℝ)
    (h : LockedView ((viewAt r m i).image (fun x => (flipX σ x.1, x.2)))) :
    ∃ j, j ≠ a ∧ j ≠ b ∧ colAt r m j ∈ waitingCol ∧
      (flipX σ (r.posAt m j), colAt r m j) ∈ lowS ((viewAt r m i).image (fun x => (flipX σ x.1, x.2))) := by
  let O := (viewAt r m i).image (fun x => (flipX σ x.1, x.2))
  have piv := arr.2.1
  have rest := arr.2.2.1
  have cap : pY O ≤ lpY r a t₀ := by
    have card : (pivs O).card = 2 := h.1.1
    have ne : (pivs O).Nonempty := Finset.card_pos.mp (by omega)
    unfold pY
    rw [dite_eq_left ne]
    apply Finset.sup'_le
    intro x hx
    obtain ⟨ho,hp⟩ := Finset.mem_filter.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨j,_,rfl⟩ := (Bridge.fb_mem_gviewF _ _ _).mp hv
    change r.posAt m j 1 ≤ _
    by_cases ja : j = a
    · subst j; exact piv.2.2.1.le
    by_cases jb : j = b
    · subst j; exact piv.2.2.2.1.le
    have dis : ∀ c, c ∈ restFam → c ∉ pivFam := by decide
    exact absurd hp (dis _ (rest.1 j ja jb))
  obtain ⟨x,hx⟩ := h.2.1
  obtain ⟨ho,hl⟩ := Finset.mem_filter.mp hx
  have hn := h.2.2.1 x ho
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ho
  obtain ⟨j,_,rfl⟩ := (Bridge.fb_mem_gviewF _ _ _).mp hv
  have low : r.posAt m j 1 < lpY r a t₀ := lt_of_lt_of_le hl cap
  have ja : j ≠ a := by intro e; subst j; exact low.ne piv.2.2.1
  have jb : j ≠ b := by intro e; subst j; exact low.ne piv.2.2.2.1
  have nv : colAt r m j ∉ ({cVertex,cEmove} : Finset Col) :=
    fun hv => (not_le.mpr low) (rest.2.2.1 j hv)
  have classify : ∀ c, c ∈ restFam → c ∉ movingS → c ∉ ({cVertex,cEmove} : Finset Col) →
      c ∈ waitingCol := by decide
  exact ⟨j,ja,jb,classify _ (rest.1 j ja jb) hn nv,hx⟩

/-- History obstruction for #3627. If all non-leaders have reached the
vertex colours and a leader still displays expansion, a specific robot
seen below the pivotal line at the initiating Look must have started
a dodge since that Look. The Look may precede the expansion Compute.
Thus the remaining geometric obligation concerns the first dodge only. -/
theorem expansion_dodge_witness {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    (a b i : Fin k) (hi : i = a ∨ i = b) (t₀ t : ℕ) (ht : t₀ ≤ t)
    (initial : ReadyW r a b t₀)
    (hprefix : ∀ u, t₀ ≤ u → u ≤ t → ArrInv r a b t₀ u)
    (single : ∀ m < t₀, ∀ σ, ¬ TwoPiv ((viewAt r m i).image (fun x => (flipX σ x.1, x.2))))
    (hex : colAt r t i = cExpansion)
    (allPlaced : ∀ j, j ≠ a → j ≠ b → colAt r t j ∈ ({cVertex,cEmove} : Finset Col)) :
    ∃ m s u j σ, t₀ ≤ m ∧ m < s ∧ s < t ∧ m < u ∧ u < s ∧ j ≠ a ∧ j ≠ b ∧
      r.ev m = .look i ∧ r.ev s = .compute i ∧ (∀ v, m < v → v < s → r.ev v ≠ .compute i) ∧ colAt r m i = cPivot ∧ (σ = 1 ∨ σ = -1) ∧
      LockedView ((viewAt r m i).image (fun x => (flipX σ x.1, x.2))) ∧
      (flipX σ (r.posAt m j), colAt r m j) ∈ lowS ((viewAt r m i).image (fun x => (flipX σ x.1, x.2))) ∧
      colAt r u j = cMv1 ∧ ∀ v, s < v → v ≤ t → colAt r v i = cExpansion := by
  have hc : colAt r t₀ i = cPivot := by
    rcases hi with rfl | rfl
    · exact initial.1.2.1
    · exact initial.1.2.2.1
  have hp : ∀ u, t₀ ≤ u → u ≤ t → colAt r u i ∈ pivFam := by
    intro u hu hut
    rcases hi with rfl | rfl
    · exact (hprefix u hu hut).2.1.1
    · exact (hprefix u hu hut).2.1.2.1
  obtain ⟨m,s,σ,hm,h0,hs,hl,_,he,hnc,cp,hσ,guard,cont⟩ :=
    expansion_origin inst r d hadm i t₀ t ht hc hp hex
  have hcut : t₀ ≤ m := le_of_not_gt (fun h => single m h σ guard.1)
  obtain ⟨j,ja,jb,hj,hseen⟩ := locked_waiter (hprefix m hcut (by omega)) i σ guard
  have hd : ∃ u, m < u ∧ u ≤ t ∧ colAt r u j = cMv1 := by
    by_contra! hn
    have hw := waiting_until_dodge inst r d hadm j m t (by omega) hj
      (fun v hv hvt => (hprefix v (by omega) hvt).2.2.1.1 j ja jb) hn
    have dis : ∀ c, c ∈ waitingCol → c ∉ ({cVertex,cEmove} : Finset Col) := by decide
    exact dis _ hw (allPlaced j ja jb)
  obtain ⟨u,hu,hut,mv⟩ := hd
  have before (v : ℕ) (sv : s < v) (vt : v ≤ t) (c : colAt r v j = cMv1) : False := by
    obtain ⟨_,_,_,_,_,_,_,excl⟩ := (hprefix v (by omega) vt).2.2.2.1
    have both := excl ⟨j, by rw [c]; decide⟩
    have col : colAt r v i = cPivot ∨ colAt r v i = cPrefree ∨ colAt r v i = cFree :=
      hi.elim (fun e => e.symm ▸ both.1) (fun e => e.symm ▸ both.2)
    rw [cont v sv vt] at col
    exact absurd col (by decide)
  have us : u < s := by
    rcases lt_trichotomy u s with h | h | h
    · exact h
    · subst u
      apply False.elim
      apply before (s+1) (by omega) (by omega)
      by_contra hne
      have diff : colAt r (s+1) j ≠ colAt r s j := by rw [mv]; exact hne
      have ej := (EntryLook.el_col (r.state s) (r.adv s) (r.ev s) j diff).1
      rw [he] at ej
      cases ej
      exact hi.elim ja jb
    · exact (before u h hut mv).elim
  exact ⟨m,s,u,j,σ,hcut,hm,hs,hu,us,ja,jb,hl,he,hnc,cp,hσ,guard,hseen,mv,cont⟩

/-! ## The phase certificate `PhaseQ` (13 Dec 06:2x ruling)

`PhaseQ Pre r a b t`: the entrant clause for `{a, b}` up to `t` (R1, in every phase) and either the
pre-ready clause `Pre` with no ready time so far, or the arranged clause `ArrInvW` on `[t₀, t]` for
the pivots `{x, y} = {a, b}` ready at `t₀ ≤ t` (R4).  `Pre` is `G` in case S1 (`cert_s1`); case S2
plugs its own pre-ready clause into `cert_phase`.  The obligations are the exact
propositions `NoEntryObl`, `S1GapObl`, and `ArrStepObl` (the five migrated `step_*_bounded`
pieces over `ReadyW`), all PROVED (`PhaseCertNoEntry.no_entry_s1`, `s1_gap`,
`PhaseCertArrStep.arr_step`). -/

/-- Every robot shows `off` at time `0`. -/
theorem col_zero {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) :
    ∀ l, colAt r 0 l = cOff := fun l => by
  have h0 : r.c₀ = PlaneInstance.initialConf axes_fat ((bhagatProg.run k).at inst.pattern) rfl
      inst := hadm.1
  show (r.c₀ l).1.2 = cOff
  rw [h0]; rfl

/-- Time `0` is not a ready time. -/
theorem not_ready_zero {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) : ¬ ReadyS1 r 0 := by
  rintro ⟨x, -, -, hx, -⟩
  rw [col_zero inst r d hadm x] at hx
  exact absurd hx (by decide)

/-- A weak ready cut is a ready time. -/
theorem readyS1_of_readyW {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (a b : Fin k) (t : ℕ) (h : ReadyW r a b t) : ReadyS1 r t :=
  ⟨a, b, h.1⟩

/-- The S1 clause is symmetric in the two ends. -/
theorem g_swap {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {Y : ℝ}
    {a b : Fin k} {t : ℕ} (hG : G inst r Y a b t) : G inst r Y b a t :=
  fun l => ⟨fun h1 h2 => (hG l).1 h2 h1, fun h => (hG l).2 h.symm⟩

/-! ## The window clauses `Win` (15 Dec ruling: approved extension of the arranged phase)

Findings #3808–#3811, #3814, #3815: the clauses of `ArrInv` bound regions only, and stale
*Compute*s of the arranged phase need history and sight facts that no `ArrInv` clause records.
`Win r a b t₀ t` collects them; it is carried on the window `[t₀, t]` by `PostQ` (in the slot of
the first-ready clause, so that every existing destructuring of `PostQ` is unchanged), it holds
at the weak cut (`win_init`), and its one-step preservation is part of the arranged step
`ArrStepObl` (piece P3).  `ArrInv` and `ArrInvW` are unchanged. -/

/-- The dodging colours. -/
def mvFam : Finset Col := {cMv1, cMv2, cMv3, cMv4}

/-- **`EmoveExp`** (#3808): an `emove` robot exists only while a pivot shows an expansion
colour. -/
def EmoveExp {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t : ℕ) : Prop :=
  ∀ l, colAt r t l = cEmove → colAt r t a ∈ expFam ∨ colAt r t b ∈ expFam

/-- **`ExpSight`** (#3810 (i); sixth ruling, 16 Dec: the decision form, replacing "the pivot sees
every `vertex` and `emove` robot", which is false: an `emove` robot in transit can be hidden by a
`vertex` robot still on `S`, witnesses #3997 and `witness_3721_expsight`).  At an idle *Look* of
a pivot `p` showing `expansion`, the other pivot being `q`:
(A) *decision*: if `q` shows `pivot`, `free` or `expansion` (both pivots on `S`, so `cxAt`, `radAt`
are the expansion circle) and every arc robot (`vertex`/`emove`) that `p` sees is a `vertex` on
`S*` (distance `2 · radAt`), then every arc robot is;
(B) *sight of a finished arc*: if every arc robot is a `vertex` on a circle `S*` of centre `(c, y_p)`
and radius `2R`, where `p` is at `R` from `c` on side `ep` and `q` between `R` and `2R` on the other
side (the `ExpPart` geometry), then `p` sees every arc robot ([Bhagat2024Fat] §3.5: a chord from
`p` to `S*` is steep, vertices are spaced, pivots and lower robots do not block it).
Both are what the `expansion` rule needs (`PhaseCertArrExp.h2p`). -/
def ExpSight {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t : ℕ) : Prop :=
  ∀ p q, ((p = a ∧ q = b) ∨ (p = b ∧ q = a)) → r.ev t = .look p →
    (r.state t).phase p = .idle → colAt r t p = cExpansion →
    (colAt r t q ∈ ({cPivot, cPrefree, cFree, cExpansion} : Finset Col) →
      (∀ l, l ≠ p → colAt r t l ∈ ({cVertex, cEmove} : Finset Col) →
        SeesFatBoundary (r.posAt t) p l →
        colAt r t l = cVertex ∧
          dist (r.posAt t l) !₂[cxAt r a b t, r.posAt t p 1] = 2 * radAt r a b t) →
      ∀ l, l ≠ p → colAt r t l ∈ ({cVertex, cEmove} : Finset Col) →
        colAt r t l = cVertex ∧
          dist (r.posAt t l) !₂[cxAt r a b t, r.posAt t p 1] = 2 * radAt r a b t) ∧
    ∀ c R ep : ℝ, 7 ≤ R → (ep = 1 ∨ ep = -1) → ep * (r.posAt t p 0 - c) = R →
      R ≤ -ep * (r.posAt t q 0 - c) → -ep * (r.posAt t q 0 - c) ≤ 2 * R →
      (∀ l, l ≠ p → colAt r t l ∈ ({cVertex, cEmove} : Finset Col) →
        colAt r t l = cVertex ∧ dist (r.posAt t l) !₂[c, r.posAt t p 1] = 2 * R) →
      ∀ l, l ≠ p → colAt r t l ∈ ({cVertex, cEmove} : Finset Col) →
        SeesFatBoundary (r.posAt t) p l

/-- **`Spacing`** (from `FreeS` at the placing *Look*): two robots on the arcs (`vertex` or
`emove`) are at least `3` apart. -/
def Spacing {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) : Prop :=
  ∀ l m, l ≠ m → colAt r t l ∈ ({cVertex, cEmove} : Finset Col) →
    colAt r t m ∈ ({cVertex, cEmove} : Finset Col) → 3 ≤ dist (r.posAt t l) (r.posAt t m)

/-- **`DodgeExcl`** (#3809 (ii), free space while dodging): a dodging robot is on a side `e` of
the centre, it is the only dodging robot of that side, and every `vertex` robot of that side is
at least `4` below the top of `S(t)` (the `FreeS` margin `b_l ≥ 4`). -/
def DodgeExcl {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ t : ℕ) : Prop :=
  ∀ l, colAt r t l ∈ mvFam → ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
    0 < e * (r.posAt t l 0 - cxAt r a b t) ∧
    (∀ m, m ≠ l → colAt r t m ∈ mvFam → ¬ 0 < e * (r.posAt t m 0 - cxAt r a b t)) ∧
    ∀ v, colAt r t v = cVertex → 0 < e * (r.posAt t v 0 - cxAt r a b t) →
      r.posAt t v 1 + 4 ≤ lpY r a t₀ + radAt r a b t

/-- **`ExpAnchor`** (16 Dec ruling on W3999c): `(c, R, e)` is an anchor of the expansion at `t`:
the pivot clause of `ExpPart` with the witnesses `c` (the original centre `cx0`), `R` (the
original radius `R0`) and `e`.  While a pivot shows an expansion colour these clauses fix `c`
(both pivots at `R`; or a pivot at `R` and the other at `2R` or moving to `c ± 2R`). -/
def ExpAnchor {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ t : ℕ) (c R e : ℝ) : Prop :=
  7 ≤ R ∧ (e = 1 ∨ e = -1) ∧
    ∀ p q : Fin k, ∀ ep : ℝ, ((p = a ∧ q = b ∧ ep = e) ∨ (p = b ∧ q = a ∧ ep = -e)) →
      R ≤ ep * (r.posAt t p 0 - c) ∧ ep * (r.posAt t p 0 - c) ≤ 2 * R ∧
      (colAt r t p = cExpansion → ep * (r.posAt t p 0 - c) = R ∧
        (ep * (tgt r t p 0 - c) = R ∨ ep * (tgt r t p 0 - c) = 2 * R)) ∧
      (colAt r t p = cPemove →
        (∀ y : P, (r.state t).phase p = .moving y → y = !₂[c + ep * (2 * R), lpY r a t₀]) ∧
        ((∀ y : P, (r.state t).phase p ≠ .moving y) → ep * (r.posAt t p 0 - c) = 2 * R)) ∧
      (colAt r t p = cExpanded → ep * (r.posAt t p 0 - c) = 2 * R) ∧
      ((colAt r t p = cPivot ∨ colAt r t p = cPrefree ∨ colAt r t p = cFree) →
        (ep * (r.posAt t p 0 - c) = R ∧ colAt r t q = cExpansion) ∨
          (ep * (r.posAt t p 0 - c) = 2 * R ∧ colAt r t q = cExpanded))

/-- **`OffClear`** (#3809 (i); split into two cases by the 16 Dec ruling on W3999c).
*Before an expansion* (no pivot shows a colour of `expFam`): an `off`/`mid` robot on the centre
line `x = cxAt` is more than `8` below `L_p`.  *During an expansion* the centre `cxAt` moves to
`cx0 ± R0/2` when the first `expand moving` pivot arrives, the landing `x` of an `align2` robot
(W3999c); the clause is then read at the *original* centre `c` of every anchor `ExpAnchor … c R e`:
an `off`/`mid` robot on the line `x = c` is more than `8` below `L_p`, and a robot that showed
another colour since `t₀` (a landed former aligner) is strictly inside, `0 < |x - c| < R`.  At the
exit (both pivots at `2R`, `cxAt = c`) the second case gives the first and `Landed`. -/
def OffClear {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ t : ℕ) : Prop :=
  (¬ (colAt r t a ∈ expFam ∨ colAt r t b ∈ expFam) →
    ∀ l, (colAt r t l = cOff ∨ colAt r t l = cMid) → r.posAt t l 0 = cxAt r a b t →
      r.posAt t l 1 + 8 < lpY r a t₀) ∧
  ((colAt r t a ∈ expFam ∨ colAt r t b ∈ expFam) → ∀ c R e : ℝ, ExpAnchor r a b t₀ t c R e →
    ∀ l, (colAt r t l = cOff ∨ colAt r t l = cMid) →
      (r.posAt t l 0 = c → r.posAt t l 1 + 8 < lpY r a t₀) ∧
      ((∃ s, t₀ ≤ s ∧ s ≤ t ∧ ¬ (colAt r s l = cOff ∨ colAt r s l = cMid)) →
        0 < |r.posAt t l 0 - c| ∧ |r.posAt t l 0 - c| < R))

/-- **`OffStill`** (#3811 F1): a robot that has shown only `off`/`mid` since `t₀` is at its
position of `t₀`. -/
def OffStill {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (t₀ t : ℕ) : Prop :=
  ∀ l, (∀ s, t₀ ≤ s → s ≤ t → colAt r s l = cOff ∨ colAt r s l = cMid) →
    r.posAt t l = r.posAt t₀ l

/-- **Step of `OffStill`** (proved): an `off`/`mid` robot moves only towards its own position. -/
theorem offStill_step {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (t₀ t : ℕ) (ht : t₀ ≤ t)
    (h : OffStill r t₀ t) : OffStill r t₀ (t + 1) := by
  intro l hl
  have hprev := h l (fun s h1 h2 => hl s h1 (by omega))
  have hct := hl t ht (by omega)
  rw [← hprev]
  rcases si_cases (r.state t) (r.adv t) (r.ev t) l (r.state (t + 1)) rfl with
      ⟨hc1, -⟩ | ⟨-, -, hc1, -⟩ | ⟨-, a, cf, -, hc1, -⟩ | ⟨y, q, -, hph0, hon, hc1, -⟩ |
        ⟨y, -, hph0, hc1, -⟩
  · show ((r.state (t + 1)).conf l).1.1 = ((r.state t).conf l).1.1
    rw [hc1]
  · show ((r.state (t + 1)).conf l).1.1 = ((r.state t).conf l).1.1
    rw [hc1]
  · exact hc1
  · have hy := offmid_pending inst r d hadm t l y hct hph0
    have hq : q ∈ segment ℝ (r.posAt t l) y := hon
    rw [hy, segment_same] at hq
    exact hc1.trans (Set.mem_singleton_iff.1 hq)
  · exact hc1.trans (offmid_pending inst r d hadm t l y hct hph0)

/-- **`ExpNoAlign`** (#3809): while a pivot shows an expansion colour no robot aligns: none shows
`align1`/`align2`, and no `off`/`mid` robot holds a snapshot whose rule outputs `align1`. -/
def ExpNoAlign {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t : ℕ) : Prop :=
  (colAt r t a ∈ expFam ∨ colAt r t b ∈ expFam) →
    ∀ l, colAt r t l ∉ ({cAlign1, cAlign2, cAlign1o} : Finset Col) ∧
      ∀ (a' : PlaneAdv k) (cf : Fin k → P × Col), (r.state t).phase l = .looked a' cf →
        (colAt r t l = cOff ∨ colAt r t l = cMid) → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
          (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 ∉ ({cAlign1, cAlign1o} : Finset Col)

/-- **`VertexLow`** (#3810): a `vertex`, `emove` or `move4` robot, and its pending target, is at
least `1` below the top of `S(t)`. -/
def VertexLow {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ t : ℕ) : Prop :=
  ∀ l, colAt r t l ∈ ({cVertex, cEmove, cMv4} : Finset Col) →
    r.posAt t l 1 + 1 ≤ lpY r a t₀ + radAt r a b t ∧
      ∀ y : P, (r.state t).phase l = .moving y → y 1 + 1 ≤ lpY r a t₀ + radAt r a b t

/-- **`AlignHist`** (#3811, #3815; extended 15 Dec to `move2` and to held snapshots, #3811,
#3849): (1) a robot showing `align1`, `align2`, `move1` or `move2` left the waiting colours at a
selecting *Look* `s₀ ≥ t₀` (its last idle `off`/`mid` *Look*), at which no `off`/`mid` robot was
higher than it (it was on the secondary line of the whole configuration, not only of its view);
(2) an `off`/`mid` robot holding a snapshot whose rule (some sign) outputs `align1` or `move1`
took it at an idle *Look* `s₀ ≥ t₀`, not computed since, at which no `off`/`mid` robot was higher
than it.  **SelHigh** (W3721Z ruling, 18 Dec): for an aligner (`align1`, `align2`, `align1o`)
and for a held snapshot whose rule outputs `align1`/`align1o`, the robot was more than `8` below
the pivots of `t₀` (`L_p`) at `s₀`, and a held snapshot's robot has not moved since.  The hidden aligners of the #3811, #3815 and #3849 witnesses violate it (with
`OffStill` for the hiding robots). -/
def AlignHist {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (t₀ t : ℕ) : Prop :=
  (∀ j, colAt r t j ∈ ({cAlign1, cAlign2, cMv1, cMv2, cAlign1o} : Finset Col) →
    ∃ s₀, t₀ ≤ s₀ ∧ s₀ < t ∧ r.ev s₀ = .look j ∧ (r.state s₀).phase j = .idle ∧
      (colAt r s₀ j = cOff ∨ colAt r s₀ j = cMid) ∧
      (∀ v, s₀ < v → v < t → r.ev v = .look j → (r.state v).phase j = .idle →
        ¬ (colAt r v j = cOff ∨ colAt r v j = cMid)) ∧
      (∀ l, (colAt r s₀ l = cOff ∨ colAt r s₀ l = cMid) → r.posAt s₀ l 1 ≤ r.posAt s₀ j 1) ∧
      ((colAt r t j = cAlign1 ∨ colAt r t j = cAlign2 ∨ colAt r t j = cAlign1o) →
        ∀ l, colAt r t₀ l = cPivot → r.posAt s₀ j 1 + 8 < r.posAt t₀ l 1)) ∧
  (∀ j (a' : PlaneAdv k) (cf : Fin k → P × Col), (r.state t).phase j = .looked a' cf →
    (colAt r t j = cOff ∨ colAt r t j = cMid) →
    (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (gRule σ (cf j).1 (cf j).2 (gviewF cf j)).1 ∈ ({cAlign1, cMv1, cAlign1o} : Finset Col)) →
    ∃ s₀, t₀ ≤ s₀ ∧ s₀ < t ∧ r.ev s₀ = .look j ∧ (r.state s₀).phase j = .idle ∧
      cf = (r.state s₀).seen ∧ (∀ v, s₀ < v → v < t → r.ev v ≠ .compute j) ∧
      (∀ l, (colAt r s₀ l = cOff ∨ colAt r s₀ l = cMid) → r.posAt s₀ l 1 ≤ r.posAt s₀ j 1) ∧
      ((∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          (gRule σ (cf j).1 (cf j).2 (gviewF cf j)).1 ∈ ({cAlign1, cAlign1o} : Finset Col)) →
        r.posAt t j = r.posAt s₀ j ∧
          ∀ l, colAt r t₀ l = cPivot → r.posAt s₀ j 1 + 8 < r.posAt t₀ l 1))

/-- **`Landed`** (third extension, #3811/#3815 findings): an `off`/`mid` robot that showed another
colour since `t₀` (a former aligner: `align2` outputs `off` at `(pivX + cx)/2`) is strictly inside
the window, `0 < |x - cx| < rad`, at every time at which a pivot shows a colour outside `expFam`
(then the pivots are symmetric about the centre, `ExpPart`). -/
def Landed {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ t : ℕ) : Prop :=
  (colAt r t a ∉ expFam ∨ colAt r t b ∉ expFam) →
    ∀ l, (colAt r t l = cOff ∨ colAt r t l = cMid) →
      (∃ s, t₀ ≤ s ∧ s ≤ t ∧ ¬ (colAt r s l = cOff ∨ colAt r s l = cMid)) →
        0 < |r.posAt t l 0 - cxAt r a b t| ∧ |r.posAt t l 0 - cxAt r a b t| < radAt r a b t

/-- **`ExpNoDodge`** (third extension, #3809 finding; strengthens `ExpNoAlign`): while a pivot
shows an expansion colour no robot shows a colour of `dodgeFam`, and no `off`/`mid` robot holds a
snapshot whose rule outputs `align1` or `move1`.  At `t + 1` it is the separate obligation
`ExpNoDodgeStepObl`, proved before `DodgePart` (no circularity). -/
def ExpNoDodge {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t : ℕ) : Prop :=
  (colAt r t a ∈ expFam ∨ colAt r t b ∈ expFam) →
    ∀ l, colAt r t l ∉ dodgeFam ∧
      ∀ (a' : PlaneAdv k) (cf : Fin k → P × Col), (r.state t).phase l = .looked a' cf →
        (colAt r t l = cOff ∨ colAt r t l = cMid) → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
          (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 ∉ ({cAlign1, cMv1, cAlign1o} : Finset Col)

/-- **The dodge part of `ExpNoDodge`** (ruling (B), 19 Dec; text of 19 Dec 00:20): while a pivot
shows an expansion colour no robot shows `move1`–`move4`, and no `off`/`mid` robot holds a snapshot
whose rule outputs `move1`. Aligning robots with a stale snapshot are not excluded. -/
def ExpNoDodge' {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t : ℕ) : Prop :=
  (colAt r t a ∈ expFam ∨ colAt r t b ∈ expFam) →
    ∀ l, colAt r t l ∉ mvFam ∧
      ∀ (a' : PlaneAdv k) (cf : Fin k → P × Col), (r.state t).phase l = .looked a' cf →
        (colAt r t l = cOff ∨ colAt r t l = cMid) → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
          (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 ≠ cMv1

/-- `ExpNoDodge` gives its dodge part. -/
theorem expNoDodge'_of {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {a b : Fin k} {t : ℕ} (h : ExpNoDodge r a b t) : ExpNoDodge' r a b t := by
  intro hx l
  obtain ⟨h1, h2⟩ := h hx l
  refine ⟨fun hm => h1 (by revert hm; generalize colAt r t l = c; revert c; decide),
    fun a' cf hph hc σ hσ hm => h2 a' cf hph hc σ hσ (by rw [hm]; decide)⟩

/-- **`DodgeHeld`** (third extension, #3809 finding (B): stale `DodgeSel` snapshots): an
`off`/`mid` robot holding a snapshot whose rule (some sign) outputs `move1` counts as the dodger
of its side `e`: no `mvFam` robot and no other such holder is on side `e`, and every `vertex`
robot of side `e` is at least `4` below the top of `S(t)` (the `DodgeExcl` margin). -/
def DodgeHeld {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ t : ℕ) : Prop :=
  ∀ j (a' : PlaneAdv k) (cf : Fin k → P × Col), (r.state t).phase j = .looked a' cf →
    (colAt r t j = cOff ∨ colAt r t j = cMid) →
    (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ (gRule σ (cf j).1 (cf j).2 (gviewF cf j)).1 = cMv1) →
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ 0 < e * (r.posAt t j 0 - cxAt r a b t) ∧
      (∀ m, colAt r t m ∈ mvFam → ¬ 0 < e * (r.posAt t m 0 - cxAt r a b t)) ∧
      (∀ m, m ≠ j → ∀ (a'' : PlaneAdv k) (cf' : Fin k → P × Col),
        (r.state t).phase m = .looked a'' cf' → (colAt r t m = cOff ∨ colAt r t m = cMid) →
        (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ (gRule σ (cf' m).1 (cf' m).2 (gviewF cf' m)).1 = cMv1) →
        ¬ 0 < e * (r.posAt t m 0 - cxAt r a b t)) ∧
      ∀ v, colAt r t v = cVertex → 0 < e * (r.posAt t v 0 - cxAt r a b t) →
        r.posAt t v 1 + 4 ≤ lpY r a t₀ + radAt r a b t

/-- **`VertexHigh`** (third extension, vertex clearance for #3814/#3821): a `vertex` or `emove`
robot, and its pending target, is at least `3` above `L_p` (placed at `topY + 3 ≥ pY + 3`, moved
horizontally only); a `move4` robot targets such a point, and stands on it when not moving. -/
def VertexHigh {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a _b : Fin k)
    (t₀ t : ℕ) : Prop :=
  (∀ l, colAt r t l ∈ ({cVertex, cEmove} : Finset Col) →
    lpY r a t₀ + 3 ≤ r.posAt t l 1 ∧
      ∀ y : P, (r.state t).phase l = .moving y → lpY r a t₀ + 3 ≤ y 1) ∧
  ∀ l, colAt r t l = cMv4 →
    (∀ y : P, (r.state t).phase l = .moving y → lpY r a t₀ + 3 ≤ y 1) ∧
    ((∀ y : P, (r.state t).phase l ≠ .moving y) → lpY r a t₀ + 3 ≤ r.posAt t l 1)

/-- **`AlSideAt x c col xp`** (W3721J ruling, 19 Dec): a pivot at abscissa `xp` is on the side
that `alignTgt` names for an aligning robot at abscissa `x` of colour `col`, centre `c`: either
side when `x = c`; otherwise the robot's own side for `align1` and the other side for
`align1o`. -/
def AlSideAt (x c : ℝ) (col : Col) (xp : ℝ) : Prop :=
  x = c ∨ (col = cAlign1o ∧ (xp - c) * (x - c) < 0) ∨ (col ≠ cAlign1o ∧ 0 < (xp - c) * (x - c))

/-- **`AlignPath`** (fourth extension, #3937 finding: align1 against a moving `move1` robot and
former aligners; side restriction W3721J, 19 Dec, finding of #3721 equal-level case (c)): an idle
`align1` robot's horizontal path, at its own height, to the half-window point
`((x_p + cx) / 2, y)` of the pivot `p` on its `alignTgt` side (`AlSideAt`; both pivots when the
robot is on the centre line) is clear of every other reservation (the
separation of `SepAt`).  At its next *Look* the `align1` rule (`TwoPiv`) moves it along one of
these paths.  In a run this comes from the selecting *Look* `s₀` (`AlignSel`: `NoMoving`, empty
half windows) and its history; the preservation is part of `WinStepObl` (PROVED). -/
def AlignPath {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t : ℕ) : Prop :=
  ∀ i, (colAt r t i = cAlign1 ∨ colAt r t i = cAlign1o) → (r.state t).phase i = .idle → ∀ p, (p = a ∨ p = b) →
    AlSideAt (r.posAt t i 0) (cxAt r a b t) (colAt r t i) (r.posAt t p 0) →
    ∀ l, l ≠ i →
    ∀ z ∈ segment ℝ (r.posAt t i) !₂[(r.posAt t p 0 + cxAt r a b t) / 2, r.posAt t i 1],
      ∀ q ∈ res r t l, 2 ≤ dist z q ∧ ((z = r.posAt t i ∧ q = r.posAt t l) ∨ 2 < dist z q)

/-- **`MvSide`** (fourth extension, #3938 finding (i)): a `move2`, `move3` or `move4` robot and
its pending target are strictly on one side of the centre line (the targets `h2`, `h3` and the
arc point `u_k` are on the robot's own side). -/
def MvSide {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t : ℕ) : Prop :=
  ∀ l, colAt r t l ∈ ({cMv2, cMv3, cMv4} : Finset Col) → ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
    0 < e * (r.posAt t l 0 - cxAt r a b t) ∧
    ∀ y : P, (r.state t).phase l = .moving y → 0 < e * (y 0 - cxAt r a b t)

/-- **`DodgePath`** (fourth extension, #3938 finding (iii): swept dodge path clearance): an idle
`move1` robot on side `e` has a clear path to its second halting point `h2 = (cx + 3e, Y + 1)`:
every point of the segment is separated from every other reservation as in `SepAt`.  In a run
this comes from the `DodgeSel` *Look* (`NoMovingSide`, the robot closest to `v_s`) and its
history; the preservation is part of `WinStepObl` (PROVED). -/
def DodgePath {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ t : ℕ) : Prop :=
  ∀ j, colAt r t j = cMv1 → (r.state t).phase j = .idle → ∀ e : ℝ, (e = 1 ∨ e = -1) →
    0 < e * (r.posAt t j 0 - cxAt r a b t) → ∀ l, l ≠ j →
    ∀ z ∈ segment ℝ (r.posAt t j) !₂[cxAt r a b t + 3 * e, lpY r a t₀ + 1],
      ∀ q ∈ res r t l, 2 ≤ dist z q ∧ ((z = r.posAt t j ∧ q = r.posAt t l) ∨ 2 < dist z q)

/-- **`VertexRows`** (fourth extension, #3940/#3814 finding: same-side row separation): two
`vertex`/`emove` robots on the same side of the centre line differ in height by at least `3`
(each is placed at `topY + 3` of its side and then moves horizontally only); a `move4` robot's
pending target (its position when not moving) is at least `3` from the height of every
`vertex`/`emove` robot on its side. -/
def VertexRows {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t : ℕ) : Prop :=
  (∀ l m, l ≠ m → colAt r t l ∈ ({cVertex, cEmove} : Finset Col) →
    colAt r t m ∈ ({cVertex, cEmove} : Finset Col) →
    0 < (r.posAt t l 0 - cxAt r a b t) * (r.posAt t m 0 - cxAt r a b t) →
    3 ≤ |r.posAt t l 1 - r.posAt t m 1|) ∧
  ∀ l m, colAt r t l = cMv4 → colAt r t m ∈ ({cVertex, cEmove} : Finset Col) →
    0 < (r.posAt t l 0 - cxAt r a b t) * (r.posAt t m 0 - cxAt r a b t) →
    (∀ y : P, (r.state t).phase l = .moving y → 3 ≤ |y 1 - r.posAt t m 1|) ∧
    ((∀ y : P, (r.state t).phase l ≠ .moving y) → 3 ≤ |r.posAt t l 1 - r.posAt t m 1|)

/-- **`FreeSide`** (fifth extension, 16 Dec ruling (1), #3995): while a pivot shows `free`, a robot
aligns or dodges, or an `off`/`mid` robot holds a snapshot whose rule outputs `align1`/`move1`, some
side `e` of the centre line has free space: every `vertex` robot of side `e` is at least `4` below
the top of `S(t)` (the `DodgeExcl` margin). -/
def FreeSide {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ t : ℕ) : Prop :=
  (colAt r t a = cFree ∨ colAt r t b = cFree ∨
    (∃ l, colAt r t l = cAlign1 ∨ colAt r t l = cAlign2 ∨ colAt r t l = cAlign1o) ∨
    (∃ l, ∃ a' : PlaneAdv k, ∃ cf : Fin k → P × Col, (r.state t).phase l = .looked a' cf ∧
      (colAt r t l = cOff ∨ colAt r t l = cMid) ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 ∈ ({cAlign1, cMv1, cAlign1o} : Finset Col)) ∨
    ∃ l, colAt r t l ∈ mvFam) →
  ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ v, colAt r t v = cVertex →
    0 < e * (r.posAt t v 0 - cxAt r a b t) → r.posAt t v 1 + 4 ≤ lpY r a t₀ + radAt r a b t

/-- **`ExpNoFree`** (fifth extension, 16 Dec ruling (1), #3995): while a pivot shows an expansion
colour, neither pivot shows `free`. -/
def ExpNoFree {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t : ℕ) : Prop :=
  (colAt r t a ∈ expFam ∨ colAt r t b ∈ expFam) → colAt r t a ≠ cFree ∧ colAt r t b ≠ cFree

/-- **`AlignPathMv`** (fifth extension, 16 Dec ruling (3), #3999 finding): the `AlignPath` clause
for a *moving* `align1` robot, read from its pending target `y` (the end of its upward step): the
horizontal path from `y` to `((x_p + cx) / 2, y_1)`, for the pivot `p` on the `alignTgt` side of
`y` (`AlSideAt`), is clear of every other reservation.  At the
arrival the robot is idle at `y` and this is `AlignPath`; it is proved at the selecting *Look*. -/
def AlignPathMv {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t : ℕ) : Prop :=
  ∀ i (y : P), (colAt r t i = cAlign1 ∨ colAt r t i = cAlign1o) → (r.state t).phase i = .moving y → ∀ p, (p = a ∨ p = b) →
    AlSideAt (y 0) (cxAt r a b t) (colAt r t i) (r.posAt t p 0) →
    ∀ l, l ≠ i → ∀ z ∈ segment ℝ y !₂[(r.posAt t p 0 + cxAt r a b t) / 2, y 1],
      ∀ q ∈ res r t l, 2 ≤ dist z q ∧ ((z = y ∧ q = r.posAt t l) ∨ 2 < dist z q)

/-- **`FreshLookClear`** at the step `t` (16 Dec 01:30 ruling on #3999, 03:1x ruling on #3998;
clause-level witnesses W3999b, W3998: endpoint clearance at `t` does not give path clearance at
`t + 1`): if `l` makes an idle *Look* at `t`, its new reservation `res r (t + 1) l` is clear of the
swept path held at `t + 1` by every other idle `align1` robot (the `AlignPath` path), moving
`align1` robot (the `AlignPathMv` path) and idle `move1` robot (the `DodgePath` path).  A premise
of the `win_step` leaves #3998/#3999; owed by the caller (`PhaseCertArrStep.fresh_look_clear`,
from the view at the *Look*: AlignSel `NoMoving`, DodgeSel `NoMovingSide`, with sight). -/
def FreshLookClear {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (a b : Fin k) (t₀ t : ℕ) : Prop :=
  ∀ l, r.ev t = .look l → (r.state t).phase l = .idle →
    (∀ i, i ≠ l → (colAt r (t + 1) i = cAlign1 ∨ colAt r (t + 1) i = cAlign1o) → (r.state (t + 1)).phase i = .idle →
      ∀ p, (p = a ∨ p = b) →
      AlSideAt (r.posAt (t + 1) i 0) (cxAt r a b (t + 1)) (colAt r (t + 1) i) (r.posAt (t + 1) p 0) →
      ∀ z ∈ segment ℝ (r.posAt (t + 1) i)
          !₂[(r.posAt (t + 1) p 0 + cxAt r a b (t + 1)) / 2, r.posAt (t + 1) i 1],
        ∀ q ∈ res r (t + 1) l, 2 ≤ dist z q ∧
          ((z = r.posAt (t + 1) i ∧ q = r.posAt (t + 1) l) ∨ 2 < dist z q)) ∧
    (∀ i (y : P), i ≠ l → (colAt r (t + 1) i = cAlign1 ∨ colAt r (t + 1) i = cAlign1o) → (r.state (t + 1)).phase i = .moving y →
      ∀ p, (p = a ∨ p = b) →
      AlSideAt (y 0) (cxAt r a b (t + 1)) (colAt r (t + 1) i) (r.posAt (t + 1) p 0) →
      ∀ z ∈ segment ℝ y !₂[(r.posAt (t + 1) p 0 + cxAt r a b (t + 1)) / 2, y 1],
        ∀ q ∈ res r (t + 1) l, 2 ≤ dist z q ∧ ((z = y ∧ q = r.posAt (t + 1) l) ∨ 2 < dist z q)) ∧
    ∀ j, j ≠ l → colAt r (t + 1) j = cMv1 → (r.state (t + 1)).phase j = .idle →
      ∀ e : ℝ, (e = 1 ∨ e = -1) → 0 < e * (r.posAt (t + 1) j 0 - cxAt r a b (t + 1)) →
      ∀ z ∈ segment ℝ (r.posAt (t + 1) j) !₂[cxAt r a b (t + 1) + 3 * e, lpY r a t₀ + 1],
        ∀ q ∈ res r (t + 1) l, 2 ≤ dist z q ∧
          ((z = r.posAt (t + 1) j ∧ q = r.posAt (t + 1) l) ∨ 2 < dist z q)

/-- **`StaleClear`** at the step `t` (same rulings; #3999 gap 3, #3472 clearance argument
#3567–#3572): (i) if `i` computes at `t` and is a moving `align1` robot at `t + 1` with pending
target `y`, the `AlignPathMv` path from `y` is clear of every other reservation at `t + 1`;
(ii) if `j` arrives at `t` showing `move1`, its `DodgePath` path at `t + 1` is clear of every other
reservation at `t + 1` (no `Win` clause carries the path of a moving `move1` robot).  A premise of
the `win_step` leaves; owed by the caller (`PhaseCertArrStep.stale_clear`). -/
def StaleClear {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (a b : Fin k) (t₀ t : ℕ) : Prop :=
  (∀ i (y : P), r.ev t = .compute i → (colAt r (t + 1) i = cAlign1 ∨ colAt r (t + 1) i = cAlign1o) →
    (r.state (t + 1)).phase i = .moving y → ∀ p, (p = a ∨ p = b) →
    AlSideAt (y 0) (cxAt r a b (t + 1)) (colAt r (t + 1) i) (r.posAt (t + 1) p 0) → ∀ l, l ≠ i →
    ∀ z ∈ segment ℝ y !₂[(r.posAt (t + 1) p 0 + cxAt r a b (t + 1)) / 2, y 1],
      ∀ q ∈ res r (t + 1) l, 2 ≤ dist z q ∧ ((z = y ∧ q = r.posAt (t + 1) l) ∨ 2 < dist z q)) ∧
  ∀ j, r.ev t = .arrive j → colAt r (t + 1) j = cMv1 → ∀ e : ℝ, (e = 1 ∨ e = -1) →
    0 < e * (r.posAt (t + 1) j 0 - cxAt r a b (t + 1)) → ∀ l, l ≠ j →
    ∀ z ∈ segment ℝ (r.posAt (t + 1) j) !₂[cxAt r a b (t + 1) + 3 * e, lpY r a t₀ + 1],
      ∀ q ∈ res r (t + 1) l, 2 ≤ dist z q ∧
        ((z = r.posAt (t + 1) j ∧ q = r.posAt (t + 1) l) ∨ 2 < dist z q)

/-- **`BandSight`** at the step `t` (03:1x ruling on #3998, `DodgeHeld` (ii); cf. #3603): an idle
`off`/`mid` robot `j` whose *Look* at `t` outputs `move1` (a DodgeSel view) sees every robot of a
dodging colour on its own side of the centre line at height at least `lpY - 2` (lower ones are
covered by `sees_up_of_above`).  A premise of `win_dodge`; owed by the caller
(`PhaseCertArrStep.band_sight`). -/
def BandSight {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (a b : Fin k) (t₀ t : ℕ) : Prop :=
  ∀ j, r.ev t = .look j → (r.state t).phase j = .idle → (colAt r t j = cOff ∨ colAt r t j = cMid) →
    (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (gRule σ (r.posAt t j) (colAt r t j) (viewAt r t j)).1 = cMv1) →
    ∀ m, m ≠ j → colAt r t m ∈ mvFam →
      0 < (r.posAt t m 0 - cxAt r a b t) * (r.posAt t j 0 - cxAt r a b t) →
      lpY r a t₀ - 2 ≤ r.posAt t m 1 → SeesFatBoundary (r.posAt t) j m

/-! ## (L) and (P), derived clauses of `Win` (18 Dec ruling; preservation in
`PhaseCertArrStepWinOff`: `landBox_step`, `selHist_step`) -/

/-- **(L) `LandBox`**: an `off`/`mid` robot that showed another colour since `t₀` is, at every
height, within `5 rad / 8` of `cxAt` outside an expansion, and within `5 R / 4` of the anchor
centre `c` during an expansion (every anchor; the anchor is unique, `wo_anchor_unique`). -/
def LandBox {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ t : ℕ) : Prop :=
  (¬ (colAt r t a ∈ expFam ∨ colAt r t b ∈ expFam) →
    ∀ l, (colAt r t l = cOff ∨ colAt r t l = cMid) →
      (∃ s, t₀ ≤ s ∧ s ≤ t ∧ ¬ (colAt r s l = cOff ∨ colAt r s l = cMid)) →
      8 * |r.posAt t l 0 - cxAt r a b t| ≤ 5 * radAt r a b t) ∧
  ((colAt r t a ∈ expFam ∨ colAt r t b ∈ expFam) → ∀ c R e : ℝ, ExpAnchor r a b t₀ t c R e →
    ∀ l, (colAt r t l = cOff ∨ colAt r t l = cMid) →
      (∃ s, t₀ ≤ s ∧ s ≤ t ∧ ¬ (colAt r s l = cOff ∨ colAt r s l = cMid)) →
      4 * |r.posAt t l 0 - c| ≤ 5 * R)

/-- An executed selection of `y` at `u`: its *Compute* turns `off`/`mid` into `align1`/`align1o`. -/
def SelExec {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (y : Fin k)
    (u : ℕ) : Prop :=
  r.ev u = .compute y ∧ (colAt r u y = cOff ∨ colAt r u y = cMid) ∧
    (colAt r (u + 1) y = cAlign1 ∨ colAt r (u + 1) y = cAlign1o)

/-- The last executed selection of `y` in `[t₀, t)`. -/
def SelRecE {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t₀ t : ℕ)
    (y : Fin k) (u : ℕ) : Prop :=
  t₀ ≤ u ∧ u < t ∧ SelExec r y u ∧ ∀ v, u < v → v < t → ¬ SelExec r y v

/-- A pending selection of `y` at `t`: a held `off`/`mid` snapshot whose rule outputs
`align1`/`align1o`. -/
def SelPend {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (y : Fin k) : Prop :=
  (colAt r t y = cOff ∨ colAt r t y = cMid) ∧ ∃ (a : PlaneAdv k) (cf : Fin k → P × Col),
    (r.state t).phase y = .looked a cf ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ((gRule σ (cf y).1 (cf y).2 (gviewF cf y)).1 = cAlign1 ∨
        (gRule σ (cf y).1 (cf y).2 (gviewF cf y)).1 = cAlign1o)

/-- A level of `y` at `t`: its last executed selection height, or its pending selection height. -/
def SelLev {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t₀ t : ℕ)
    (y : Fin k) (g : ℝ) : Prop :=
  (∃ u, SelRecE r t₀ t y u ∧ g = r.posAt u y 1) ∨ (SelPend r t y ∧ g = r.posAt t y 1)

/-- **(P) the persistent selector history** at `t`. -/
def SelHist {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (t₀ t : ℕ) : Prop :=
  (∀ y u, colAt r t y ∈ waitingCol → SelRecE r t₀ t y u →
    r.posAt u y 1 ≤ r.posAt t y 1 ∧ r.posAt t y 1 ≤ r.posAt u y 1 + 3 ∧
    (∀ z : P, (r.state t).phase y = .moving z → z 1 = r.posAt u y 1 + 3) ∧
    (((∀ z : P, (r.state t).phase y ≠ .moving z) ∨
        (colAt r t y ≠ cAlign1 ∧ colAt r t y ≠ cAlign1o)) →
      r.posAt t y 1 = r.posAt u y 1 + 3)) ∧
  (∀ y, (colAt r t y = cAlign1 ∨ colAt r t y = cAlign1o ∨ colAt r t y = cAlign2) →
    ∃ u, SelRecE r t₀ t y u) ∧
  (∀ x y, x ≠ y → colAt r t x ∈ waitingCol → colAt r t y ∈ waitingCol →
    ∀ gx gy, SelLev r t₀ t x gx → SelLev r t₀ t y gy → ¬ (gy < gx ∧ gx < gy + 3)) ∧
  (∀ z y, z ≠ y → colAt r t z ∈ waitingCol → (∀ u, ¬ SelRecE r t₀ t z u) →
    colAt r t y ∈ waitingCol → ∀ g, SelLev r t₀ t y g → r.posAt t z 1 ≤ g)

/-- **The window clauses** at `t`, for the pivots `a`, `b` weakly ready at `t₀`.  The fourth
extension (15 Dec, #3937/#3938/#3940) is grouped with `DodgeHeld` in the thirteenth slot, so that
every existing fourteen-component destructuring (`… , -, hVH⟩`) is unchanged; the fifth (16 Dec:
`FreeSide`, `ExpNoFree`, `AlignPathMv`, `CutQuiet` of the cut) is grouped with `DodgeHeld` itself,
which every consumer binds with `-`.  Sixth (18 Dec ruling, #3721): the derived invariants
`LandBox` (L) and `SelHist` (P) sit next to `CutQuiet` (`win_landBox`, `win_selHist`,
`win_cutQuiet`); init `landBox_init`, `selHist_init`; step `landBox_step`, `selHist_step`
(`PhaseCertArrStepWinOff`), used in `win_step`. -/
def Win {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ t : ℕ) : Prop :=
  EmoveExp r a b t ∧ ExpSight r a b t ∧ Spacing r t ∧ DodgeExcl r a b t₀ t ∧
    OffClear r a b t₀ t ∧ AlignHist r t₀ t ∧ ExpNoAlign r a b t ∧ VertexLow r a b t₀ t ∧
    OffStill r t₀ t ∧ Landed r a b t₀ t ∧ HeldNoEntry r t ∧ ExpNoDodge r a b t ∧
    ((DodgeHeld r a b t₀ t ∧ FreeSide r a b t₀ t ∧ ExpNoFree r a b t ∧
        AlignPathMv r a b t ∧
        (CutQuiet r t₀ ∧ LandBox r a b t₀ t ∧ SelHist r t₀ t)) ∧ AlignPath r a b t ∧ MvSide r a b t ∧ DodgePath r a b t₀ t ∧
      VertexRows r a b t) ∧ VertexHigh r a b t₀ t

/-- At a weak cut every robot shows `pivot`, `off` or `mid`. -/
theorem readyW_cols {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {a b : Fin k} {t₀ : ℕ} (hw : ReadyW r a b t₀) (l : Fin k) :
    colAt r t₀ l = cPivot ∨ colAt r t₀ l = cOff ∨ colAt r t₀ l = cMid := by
  obtain ⟨⟨_, ha, hb, _, hr⟩, _⟩ := hw
  by_cases hla : l = a
  · subst hla; exact Or.inl ha
  by_cases hlb : l = b
  · subst hlb; exact Or.inl hb
  exact Or.inr (hr l hla hlb).1

/-- **Creation**: at the cut no robot has left `off`/`mid` yet. -/
theorem landBox_init {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (a b : Fin k) (t₀ : ℕ) : LandBox r a b t₀ t₀ := by
  refine ⟨fun _ l hl ⟨s, h1, h2, h3⟩ => ?_, fun _ _ _ _ _ l hl ⟨s, h1, h2, h3⟩ => ?_⟩ <;>
  · rw [show s = t₀ by omega] at h3; exact absurd hl h3

/-- **Initialization** of (P): no selection in `[t₀, t₀)`, no pending one at the cut. -/
theorem selHist_init {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (a b : Fin k) (t₀ : ℕ) (hw : ReadyW r a b t₀) (hAH : AlignHist r t₀ t₀) :
    SelHist r t₀ t₀ := by
  have hE : ∀ y u, ¬ SelRecE r t₀ t₀ y u := fun y u h => by
    obtain ⟨h1, h2, -⟩ := h; omega
  have hP : ∀ y, ¬ SelPend r t₀ y := by
    rintro y ⟨hom, a', cf, hph, σ, hσ, hout⟩
    obtain ⟨s₀, h1, h2, -⟩ := hAH.2 y a' cf hph hom
      ⟨σ, hσ, by rcases hout with h | h <;> rw [h] <;> decide⟩
    omega
  have hL : ∀ y g, ¬ SelLev r t₀ t₀ y g := by
    rintro y g (⟨u, hu, -⟩ | ⟨hp, -⟩)
    · exact hE y u hu
    · exact hP y hp
  refine ⟨fun y u _ hu => absurd hu (hE y u), fun y hy => ?_,
    fun x y _ _ _ gx gy hx => absurd hx (hL x gx), fun z y _ _ _ _ g hy => absurd hy (hL y g)⟩
  exfalso
  rcases readyW_cols hw y with h | h | h <;> rcases hy with h' | h' | h' <;> rw [h] at h' <;>
    exact absurd h' (by decide)

/-- The `LandBox` clause of `Win`. -/
theorem win_landBox {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {a b : Fin k} {t₀ t : ℕ} (h : Win r a b t₀ t) : LandBox r a b t₀ t :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1

/-- The `SelHist` clause of `Win`. -/
theorem win_selHist {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {a b : Fin k} {t₀ t : ℕ} (h : Win r a b t₀ t) : SelHist r t₀ t :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.2

/-- The `CutQuiet` clause of `Win`. -/
theorem win_cutQuiet {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {a b : Fin k} {t₀ t : ℕ} (h : Win r a b t₀ t) : CutQuiet r t₀ :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.2.1

/-- **Initialization of `Win`** at a weak and clean cut: only `pivot`, `off` and `mid` are shown,
the `off`/`mid` robots are more than `8` below `L_p`, no held snapshot outputs `align1`/`move1`
(`CutClean`), and `OffStill` is trivial at `t₀`. -/
theorem win_init {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (a b : Fin k) (t₀ : ℕ) (hw : ReadyW r a b t₀) (hc : CutClean r t₀) : Win r a b t₀ t₀ := by
  have nm : ∀ l (S : Finset Col), cPivot ∉ S → cOff ∉ S → cMid ∉ S → colAt r t₀ l ∉ S := by
    intro l S h1 h2 h3 h
    rcases readyW_cols hw l with e | e | e <;> rw [e] at h
    · exact h1 h
    · exact h2 h
    · exact h3 h
  have hAH : AlignHist r t₀ t₀ :=
    ⟨fun j hj => absurd hj (nm j _ (by decide) (by decide) (by decide)),
      fun j a' cf hj hcj ⟨σ, hσ, hout⟩ => absurd hout (hc.1 j a' cf hj hcj σ hσ)⟩
  have hSH := selHist_init r a b t₀ hw hAH
  obtain ⟨⟨_, ha, hb, _, hr⟩, _⟩ := hw
  refine ⟨fun l hl => ?_, fun p q hpq _ _ hc => ?_, fun l m _ hl _ => ?_, fun l hl => ?_,
    ⟨fun _ l hl _ => ?_, fun hx => ?_⟩, ⟨fun j hj => ?_, fun j a' cf hj hcj ⟨σ, hσ, hout⟩ => ?_⟩, fun hx => ?_,
    fun l hl => ?_, fun l _ => rfl, fun _ l hl ⟨s, hs1, hs2, hs⟩ => ?_, hc.2.1, fun hx => ?_,
    ⟨⟨fun j a' cf hj hcj ⟨σ, hσ, hout⟩ => ?_, fun hfs => ?_, fun hx => ?_,
      fun i _ hi => absurd (show colAt r t₀ i ∈ ({cAlign1, cAlign1o} : Finset Col) by rcases hi with h | h <;> rw [h] <;> decide) (nm i _ (by decide) (by decide) (by decide)), ⟨hc.2.2, landBox_init r a b t₀, hSH⟩⟩, fun i hi _ _ _ _ _ => ?_, fun l hl => ?_,
      fun j hj _ _ _ _ => ?_, ⟨fun l _ _ hl _ _ => ?_, fun l _ hl _ _ => ?_⟩⟩,
    fun l hl => ?_, fun l hl => ?_⟩
  · exact absurd (by rw [hl]; decide) (nm l {cEmove} (by decide) (by decide) (by decide))
  · exact absurd (by rw [hc]; decide) (nm p {cExpansion} (by decide) (by decide) (by decide))
  · exact absurd hl (nm l _ (by decide) (by decide) (by decide))
  · exact absurd hl (nm l _ (by decide) (by decide) (by decide))
  · have hla : l ≠ a := by
      rintro rfl
      rcases hl with h | h <;> rw [ha] at h <;> exact absurd h (by decide)
    have hlb : l ≠ b := by
      rintro rfl
      rcases hl with h | h <;> rw [hb] at h <;> exact absurd h (by decide)
    exact (hr l hla hlb).2
  · rw [ha, hb] at hx
    exact absurd hx (by decide)
  · exact absurd hj (nm j _ (by decide) (by decide) (by decide))
  · exact absurd hout (hc.1 j a' cf hj hcj σ hσ)
  · rw [ha, hb] at hx
    exact absurd hx (by decide)
  · exact absurd hl (nm l _ (by decide) (by decide) (by decide))
  · obtain rfl : s = t₀ := le_antisymm hs2 hs1
    exact absurd hl hs
  · rw [ha, hb] at hx
    exact absurd hx (by decide)
  · exact (hc.1 j a' cf hj hcj σ hσ (by rw [hout]; decide)).elim
  · exfalso
    rcases hfs with h | h | ⟨l, h | h | h⟩ | ⟨l, a', cf, hph, hcl, σ, hσ, hout⟩ | ⟨l, h⟩
    · rw [ha] at h; exact absurd h (by decide)
    · rw [hb] at h; exact absurd h (by decide)
    · exact nm l {cAlign1} (by decide) (by decide) (by decide) (by rw [h]; decide)
    · exact nm l {cAlign2} (by decide) (by decide) (by decide) (by rw [h]; decide)
    · exact nm l {cAlign1o} (by decide) (by decide) (by decide) (by rw [h]; decide)
    · exact hc.1 l a' cf hph hcl σ hσ hout
    · exact nm l mvFam (by decide) (by decide) (by decide) h
  · rw [ha, hb] at hx
    exact absurd hx (by decide)
  · exact absurd (show colAt r t₀ i ∈ ({cAlign1, cAlign1o} : Finset Col) by rcases hi with h | h <;> rw [h] <;> decide) (nm i _ (by decide) (by decide) (by decide))
  · exact absurd hl (nm l _ (by decide) (by decide) (by decide))
  · exact absurd (by rw [hj]; decide) (nm j {cMv1} (by decide) (by decide) (by decide))
  · exact absurd hl (nm l _ (by decide) (by decide) (by decide))
  · exact absurd (by rw [hl]; decide) (nm l {cMv4} (by decide) (by decide) (by decide))
  · exact absurd hl (nm l _ (by decide) (by decide) (by decide))
  · exact absurd (by rw [hl]; decide) (nm l {cMv4} (by decide) (by decide) (by decide))

/-- **`HeldNoEntry` at `t + 1`** (proved): from the pivot clauses at `t + 1` and `NoEntryRule`
up to `t` (supplied to the arranged step by `phase_step`). -/
theorem heldNoEntry_step {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {a b x y : Fin k} {t₀ t : ℕ} (hxy : ({x, y} : Finset (Fin k)) = {a, b})
    (hA : ArrInv r x y t₀ (t + 1)) (hno : NoEntryRule r {a, b} t) : HeldNoEntry r (t + 1) :=
  heldNoEntry_of_rule r x y (t + 1) hA.2.1.1 hA.2.1.2.1 (by rw [hxy, Nat.add_sub_cancel]; exact hno)

/-- **The arranged clause** at `t` (R4): pivots `{x, y} = {a, b}` weakly ready at the first ready time `t₀ ≤ t`, and
`ArrInvW` on the whole window `[t₀, t]`, with the window clauses `Win` (15 Dec; stored next to
the first-ready clause). -/
def PostQ {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t : ℕ) : Prop :=
  ∃ x y t₀, ({x, y} : Finset (Fin k)) = {a, b} ∧ t₀ ≤ t ∧
    ((∀ s < t₀, ¬ ReadyS1 r s) ∧ ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) ∧
    ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s

/-- **The phase certificate** at `t`. -/
def PhaseQ (Pre : ℕ → Prop) {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (a b : Fin k) (t : ℕ) : Prop :=
  Entrants r {a, b} t ∧ ((Pre t ∧ ∀ s ≤ t, ¬ ReadyS1 r s) ∨ PostQ r a b t)

/-- **Obligation 1** (non-entry; PROVED by `PhaseCertNoEntry.no_entry_s1`): at every idle
*Look* up to `t` of a robot outside `{a, b}`, the rule does not enter `candFam ∪ pivFam`, given the certificate on the prefix.
*Look*s before the first ready time stay in it: a pending pre-ready *Look* may be computed
after the ready time (the cut `readyW_cut` needs `NoEntryRule r {a, b} (T - 1)`), and the
pre-ready clause at later times says nothing about it. -/
def NoEntryObl (Pre : ℕ → Prop) {k : ℕ} {inst : PlaneInstance k}
    (r : Stmts.Run bhagatProg k inst) (a b : Fin k) : Prop :=
  ∀ t, (∀ s ≤ t, Inv r s ∧ PhaseQ Pre r a b s) → NoEntryRule r {a, b} t

/-- **Obligation 2** (#3405 final-`x` gap; PROVED below by `s1_gap`): at the first S1
ready time the two pivots are at least `14` apart horizontally. -/
def S1GapObl {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst) (Y : ℝ)
    (a b : Fin k) : Prop :=
  ∀ T (x y : Fin k), ({x, y} : Finset (Fin k)) = {a, b} →
    (∀ s ≤ T, Inv r s ∧ G inst r Y a b s) → (∀ s < T, ¬ ReadyS1 r s) → x ≠ y →
    colAt r T x = cPivot → colAt r T y = cPivot → r.posAt T x 1 = r.posAt T y 1 →
    14 ≤ |r.posAt T x 0 - r.posAt T y 0|

/-- **The arranged step** (the five `step_*_bounded` pieces after the `ReadyW` migration):
`ArrInvW` on `[t₀, t]`, `Inv` up to `t + 1` and the entrant clause for `{a, b}` up to `t + 1`
(no other robot ever shows a colour of `candFam ∪ pivFam`; 14 Dec: the full clause, not only
pivot uniqueness, since an `off`/`mid` *Compute* without a two-pivot view goes through
`selectRule`, finding of #3622) give `ArrInv` at `t + 1`; since 15 Dec also the window
clauses `Win` on `[t₀, t]` are given and `Win` at `t + 1` is owed (`arrStepObl_of`); third
extension: also `NoEntryRule` up to `t` is given (from `NoEntryObl` in `phase_step`). -/
def ArrStepObl {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (a b : Fin k) : Prop :=
  ∀ (x y : Fin k) (t₀ t : ℕ), ({x, y} : Finset (Fin k)) = {a, b} → t₀ ≤ t →
    (∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s) → (∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) →
    (∀ s ≤ t + 1, Inv r s) → Entrants r {a, b} (t + 1) → NoEntryRule r {a, b} t →
    ArrInv r x y t₀ (t + 1) ∧ Win r x y t₀ (t + 1)

/-- **The successor `ExpNoDodge`** (third extension, 15 Dec 09:44 ruling): `ExpNoDodge` at `t + 1`
from the windows on `[t₀, t]` only, without `ArrInv` at `t + 1` (so `DodgePart` at `t + 1` may
use it without a circular assumption). -/
def ExpNoDodgeStepObl {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (a b : Fin k) : Prop :=
  ∀ (x y : Fin k) (t₀ t : ℕ), ({x, y} : Finset (Fin k)) = {a, b} → t₀ ≤ t →
    (∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s) → (∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) →
    (∀ s ≤ t + 1, Inv r s) → Entrants r {a, b} (t + 1) → NoEntryRule r {a, b} t →
    ExpNoDodge r x y (t + 1)

/-- **The `ArrInv` half of the arranged step** (the five clause pieces of #3797), with the
window clauses on `[t₀, t]` and the successor `ExpNoDodge` (third extension) available. -/
def ArrInvStepObl {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (a b : Fin k) : Prop :=
  ∀ (x y : Fin k) (t₀ t : ℕ), ({x, y} : Finset (Fin k)) = {a, b} → t₀ ≤ t →
    (∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s) → (∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) →
    (∀ s ≤ t + 1, Inv r s) → Entrants r {a, b} (t + 1) → ExpNoDodge r x y (t + 1) →
    ArrInv r x y t₀ (t + 1)

/-- **The `Win` half of the arranged step**: init is `win_init`; this is the stale-*Compute*,
progress and arrival preservation of `Win`, with `NoEntryRule` up to `t`, the successor
`ExpNoDodge` and `ArrInv` at `t + 1` available (`HeldNoEntry` at `t + 1` is `heldNoEntry_step`). -/
def WinStepObl {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (a b : Fin k) : Prop :=
  ∀ (x y : Fin k) (t₀ t : ℕ), ({x, y} : Finset (Fin k)) = {a, b} → t₀ ≤ t →
    (∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s) → (∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) →
    (∀ s ≤ t + 1, Inv r s) → Entrants r {a, b} (t + 1) → NoEntryRule r {a, b} t →
    ExpNoDodge r x y (t + 1) → ArrInv r x y t₀ (t + 1) → Win r x y t₀ (t + 1)

/-- The successor `ExpNoDodge`, then the two halves, give the arranged step. -/
theorem arrStepObl_of {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {a b : Fin k} (hE : ExpNoDodgeStepObl r a b) (hA : ArrInvStepObl r a b)
    (hW : WinStepObl r a b) : ArrStepObl r a b := by
  intro x y t₀ t hxy ht hH hWin hinv hent hno
  have hX := hE x y t₀ t hxy ht hH hWin hinv hent hno
  have h := hA x y t₀ t hxy ht hH hWin hinv hent hX
  exact ⟨h, hW x y t₀ t hxy ht hH hWin hinv hent hno hX h⟩

/-! ## The #3405 gap from the history (13 Dec ruling, reopened task)

Plane geometry (`sees_line`), the rule of an end (`hSide_inward`, `hDest_gap`, `vDest_dir`,
`end_dir`, frame flips), and the run (`XA`, `XB`, `xi_step`, `xi_all`, `s1_gap`,
`s1GapObl_of`).  The helpers `pc_*` apply the shared `Shared.dus_*` (`Shared/DupLsUnitSq`), as do the
`ls_*` of `EntrantsS1B4Seen`. -/
theorem pc_dist_sq (a b : P) :
    dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := Shared.dus_dist_sq a b

theorem pc_unit_sq (a b : P) :
    dist a b ≤ 1 ↔ (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 ≤ 1 := Shared.dus_unit_sq a b

theorem pc_sep_sq {a b : P} (h : 2 ≤ dist a b) :
    4 ≤ (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := Shared.dus_sep_sq h

theorem pc_two_balls {z a b : P} (ha : dist z a ≤ 1) (hb : dist z b ≤ 1)
    (hab : 2 ≤ dist a b) :
    z 0 = (a 0 + b 0) / 2 ∧ z 1 = (a 1 + b 1) / 2 := Shared.dus_two_balls ha hb hab

theorem pc_vertical {z a : P} (h : dist z a ≤ 1) :
    z 1 - 1 ≤ a 1 ∧ a 1 ≤ z 1 + 1 := Shared.dus_vertical h

theorem pc_abs_x (a b : P) : |a 0 - b 0| ≤ dist a b := by
  have h := pc_dist_sq a b
  by_contra! hn
  have := mul_self_lt_mul_self dist_nonneg hn
  rw [abs_mul_abs_self] at this
  nlinarith only [this, h, sq_nonneg (a 1 - b 1)]

theorem pc_segment_parameter (p z w : P) (hw : w ∈ segment ℝ p z) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, w = p + t • (z - p) := by
  rw [segment_eq_image'] at hw
  obtain ⟨s, hs, hsw⟩ := hw
  exact ⟨s, hs, hsw.symm⟩

/-- **A high robot sees a robot not below a given lower robot** (plane geometry, unit discs,
boundary sight): if robot `n` is more than `2` below robot `d`, then `d` sees some robot `f`
whose centre is not below that of `n`.  Segment from the bottom point of `d` to a point just
inside the top of `n`: discs centred strictly below `n` (by less than a chosen margin) never
meet it. -/
theorem sees_line {k : ℕ} (c : Fin k → P) (hsep : ∀ a b, a ≠ b → 2 ≤ dist (c a) (c b))
    (d n : Fin k) (hn : c n 1 + 2 < c d 1) :
    ∃ f, f ≠ d ∧ c n 1 ≤ c f 1 ∧ SeesFatBoundary c d f := by
  classical
  have hnd : n ≠ d := by rintro rfl; linarith only [hn]
  -- the margin
  set Lw := Finset.univ.filter (fun l : Fin k => c l 1 < c n 1)
  obtain ⟨δ, hδ0, hδ1, hδg⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ l, c l 1 < c n 1 → δ ≤ c n 1 - c l 1 := by
    by_cases hL : Lw.Nonempty
    · refine ⟨min 1 (Lw.inf' hL (fun l => c n 1 - c l 1)), lt_min one_pos ?_, min_le_left _ _,
        fun l hl => (min_le_right _ _).trans (Finset.inf'_le _ (by simp [Lw, hl]))⟩
      rw [Finset.lt_inf'_iff]
      intro l hl
      simp only [Lw, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      linarith only [hl]
    · refine ⟨1, one_pos, le_rfl, fun l hl => (hL ⟨l, by simp [Lw, hl]⟩).elim⟩
  set p : P := !₂[c d 0, c d 1 - 1]
  have hp0 : p 0 = c d 0 := by simp [p]
  have hp1 : p 1 = c d 1 - 1 := by simp [p]
  set Y : ℝ := c n 1 + 1 - δ / 2 with hYdef
  have hY : Y < p 1 := by rw [hp1]; linarith only [hYdef, hn, hδ0]
  let bad : Fin k × Fin k → ℝ := fun ab =>
    ((c ab.1 0 + c ab.2 0) / 2 - p 0) * (Y - p 1) / ((c ab.1 1 + c ab.2 1) / 2 - p 1)
      - c n 0 + p 0
  obtain ⟨s, hs, hsbad⟩ :=
    (Set.Icc_infinite (show (0 : ℝ) < δ / 2 by linarith)).exists_notMem_finset
      (Finset.univ.image bad)
  set q : P := !₂[c n 0 + s, Y]
  have hq0 : q 0 = c n 0 + s := by simp [q]
  have hq1 : q 1 = Y := by simp [q]
  have hqn : dist q (c n) ≤ 1 := by
    apply (pc_unit_sq q (c n)).2
    rw [hq0, hq1, hYdef]
    have hm : 0 ≤ (δ / 2 - s) * (δ / 2 + s) :=
      mul_nonneg (sub_nonneg.mpr hs.2) (by linarith only [hδ0, hs.1])
    have hδm : 0 ≤ δ * (1 - δ) := mul_nonneg hδ0.le (sub_nonneg.mpr hδ1)
    nlinarith only [hm, hδm, hδ0]
  set L : ℝ → P := fun t => p + t • (q - p)
  have hLi : ∀ t i, L t i = p i + t * (q i - p i) := by intro t i; simp [L]
  have hLc : Continuous L := by fun_prop
  set S : Set ℝ := Set.Icc 0 1 ∩ ⋃ l : Fin k, ⋃ (_ : l ≠ d), {t | dist (L t) (c l) ≤ 1}
  have hUcl : IsClosed (⋃ l : Fin k, ⋃ (_ : l ≠ d), {t | dist (L t) (c l) ≤ 1}) :=
    isClosed_iUnion_of_finite fun l => isClosed_iUnion_of_finite fun _ =>
      isClosed_le (hLc.dist continuous_const) continuous_const
  have hSc : IsCompact S := isCompact_Icc.inter_right hUcl
  have hmemS : ∀ t, t ∈ S ↔ t ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ l, l ≠ d ∧ dist (L t) (c l) ≤ 1 := by
    intro t; simp [S]
  have hL0 : L 0 = p := by simp [L]
  have hL1 : L 1 = q := by simp [L]
  have hSn : S.Nonempty :=
    ⟨1, (hmemS 1).2 ⟨⟨zero_le_one, le_rfl⟩, n, hnd, by simpa only [hL1] using hqn⟩⟩
  obtain ⟨τ, hτS, hτmin⟩ := hSc.exists_isMinOn hSn continuous_id.continuousOn
  obtain ⟨hτI, f, hfd, hzf⟩ := (hmemS τ).1 hτS
  set z := L τ with hzdef
  have hzeroBall (h0 : (0 : ℝ) = τ) (l : Fin k) (hl : dist z (c l) ≤ 1) :
      dist p (c l) ≤ 1 := by
    have hz0 : z = p := (congrArg L h0).symm.trans hL0
    rw [← hz0]
    exact hl
  have hfirst : ∀ t ∈ Set.Icc (0 : ℝ) τ, ∀ l, l ≠ d →
      dist (L t) (c l) ≤ 1 → t = τ := by
    intro t ht l hld hb
    have htS : t ∈ S := (hmemS t).2 ⟨⟨ht.1, ht.2.trans hτI.2⟩, l, hld, hb⟩
    exact le_antisymm ht.2 (hτmin htS)
  have hz1 : z 1 = p 1 + τ * (Y - p 1) := by rw [hzdef, hLi, hq1]
  have hpd : dist p (c d) = 1 := by
    have hs' := pc_dist_sq p (c d)
    rw [hp0, hp1] at hs'
    have hsq : dist p (c d) ^ 2 = 1 := by rw [hs']; ring
    have hm : (dist p (c d) - 1) * (dist p (c d) + 1) = 0 := by nlinarith only [hsq]
    rcases mul_eq_zero.mp hm with h | h
    · linarith only [h]
    · linarith only [h, dist_nonneg (x := p) (y := c d)]
  have hbot : ∀ l, l ≠ d → dist p (c l) ≤ 1 → c l 0 = p 0 ∧ c l 1 = p 1 - 1 := by
    intro l hld hl
    obtain ⟨hx, hy⟩ := pc_two_balls hpd.le hl (hsep d l (Ne.symm hld))
    exact ⟨by linarith only [hx, hp0], by linarith only [hy, hp1]⟩
  have hclear : ∀ l, l ≠ d → l ≠ f → ¬ dist z (c l) ≤ 1 := by
    intro l hld hlf hzl
    rcases eq_or_lt_of_le hτI.1 with h0 | hpos
    · obtain ⟨fx, fy⟩ := hbot f hfd (hzeroBall h0 f hzf)
      obtain ⟨lx, ly⟩ := hbot l hld (hzeroBall h0 l hzl)
      have hs' := pc_sep_sq (hsep f l (Ne.symm hlf))
      rw [fx, fy, lx, ly] at hs'
      norm_num at hs'
    · obtain ⟨m0, m1⟩ := pc_two_balls hzf hzl (hsep f l (Ne.symm hlf))
      have hx : z 0 - p 0 = τ * (c n 0 + s - p 0) := by
        rw [hzdef, hLi, hq0]
        ring
      have hy : z 1 - p 1 = τ * (Y - p 1) := by rw [hz1]; ring
      apply hsbad
      rw [Finset.mem_image]
      refine ⟨(f, l), Finset.mem_univ _, ?_⟩
      show ((c f 0 + c l 0) / 2 - p 0) * (Y - p 1) / ((c f 1 + c l 1) / 2 - p 1)
        - c n 0 + p 0 = s
      rw [← m0, ← m1, hx, hy]
      field_simp [hpos.ne', (sub_neg.mpr hY).ne]
      ring
  have hheight := pc_vertical hzf
  have hfLow : c n 1 ≤ c f 1 := by
    rcases eq_or_lt_of_le hτI.1 with h0 | hpos
    · have hf := (hbot f hfd (hzeroBall h0 f hzf)).2
      linarith only [hf, hp1, hn]
    · have hzY : Y ≤ z 1 := by
        rw [hz1]
        have hm := mul_le_mul_of_nonneg_right hτI.2 (sub_nonneg.mpr hY.le)
        nlinarith only [hm, hτI.2, hY]
      by_contra! hlt
      have hg := hδg f hlt
      linarith only [hg, hheight.1, hzY, hYdef, hδ0]
  have hpf : 1 ≤ dist p (c f) := by
    have hs' := hsep d f (Ne.symm hfd)
    have ht := dist_triangle (c d) p (c f)
    rw [dist_comm (c d) p, hpd] at ht
    linarith only [hs', ht]
  have hzSphere : dist z (c f) = 1 := by
    have hcont : Continuous (fun t => dist (L t) (c f)) := hLc.dist continuous_const
    obtain ⟨t, ht, htf⟩ := intermediate_value_Icc' hτI.1 hcont.continuousOn
      (show (1 : ℝ) ∈ Set.Icc (dist (L τ) (c f)) (dist (L 0) (c f)) by
        rw [hL0]
        exact ⟨hzf, hpf⟩)
    have htau := hfirst t ht f hfd htf.le
    simpa only [htau] using htf
  refine ⟨f, hfd, hfLow, p, Metric.mem_sphere.2 hpd, z,
    Metric.mem_sphere.2 hzSphere, fun l hld hlf => ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro w ⟨hw, hwb⟩
  obtain ⟨σ, hσ, hwσ⟩ := pc_segment_parameter p z w hw
  have hzp : z - p = τ • (q - p) := by
    rw [hzdef]
    simp [L]
  have hwL : w = L (σ * τ) := by rw [hwσ, hzp, smul_smul]
  have hwb' : dist (L (σ * τ)) (c l) ≤ 1 := by
    rw [← hwL]
    exact Metric.mem_closedBall.1 hwb
  have htI : σ * τ ∈ Set.Icc (0 : ℝ) τ := by
    refine ⟨mul_nonneg hσ.1 hτI.1, ?_⟩
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hσ.2 hτI.1
  have htau := hfirst (σ * τ) htI l hld hwb'
  rw [htau] at hwb'
  exact hclear l hld hlf hwb'


/-- **F3, upward fat sight** (third extension, #3811/#3815 findings): from the top point of robot
`i` towards a point at height `Y` inside the disc of a robot `j` (`c i 1 + 1 < Y`,
`|Y - c j 1| < 1`), the first disc met is seen by `i`; that robot `f` is strictly above `i`, at
most `Y + 1` high, and within `dist (c j) (c i) + 4` of `i`. -/
theorem sees_up {k : ℕ} (c : Fin k → P) (hsep : ∀ a b, a ≠ b → 2 ≤ dist (c a) (c b))
    (i j : Fin k) (hji : j ≠ i) (Y : ℝ) (hY : c i 1 + 1 < Y) (hYj : |Y - c j 1| < 1) :
    ∃ f, f ≠ i ∧ c i 1 < c f 1 ∧ c f 1 ≤ Y + 1 ∧ dist (c f) (c i) ≤ dist (c j) (c i) + 4 ∧
      SeesFatBoundary c i f := by
  classical
  set p : P := !₂[c i 0, c i 1 + 1]
  have hp0 : p 0 = c i 0 := by simp [p]
  have hp1 : p 1 = c i 1 + 1 := by simp [p]
  have hYp : p 1 < Y := by rw [hp1]; exact hY
  set ε : ℝ := 1 - |Y - c j 1| with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith only [hYj]
  let bad : Fin k × Fin k → ℝ := fun ab =>
    ((c ab.1 0 + c ab.2 0) / 2 - p 0) * (Y - p 1) / ((c ab.1 1 + c ab.2 1) / 2 - p 1)
      - c j 0 + p 0
  obtain ⟨s, hs, hsbad⟩ :=
    (Set.Icc_infinite hε).exists_notMem_finset (Finset.univ.image bad)
  set q : P := !₂[c j 0 + s, Y]
  have hq0 : q 0 = c j 0 + s := by simp [q]
  have hq1 : q 1 = Y := by simp [q]
  have hqn : dist q (c j) ≤ 1 := by
    apply (pc_unit_sq q (c j)).2
    rw [hq0, hq1]
    have e1 : (c j 0 + s - c j 0) ^ 2 = s * s := by ring
    rw [e1]
    have h1 : s * s ≤ ε * ε := mul_self_le_mul_self hs.1 hs.2
    rw [hεdef] at h1
    have h2 : (Y - c j 1) ^ 2 = |Y - c j 1| ^ 2 := (sq_abs _).symm
    have h4 : 0 ≤ |Y - c j 1| * (1 - |Y - c j 1|) :=
      mul_nonneg (abs_nonneg _) (by linarith only [hYj])
    nlinarith only [h1, h2, h4]
  set L : ℝ → P := fun t => p + t • (q - p)
  have hLi : ∀ t i, L t i = p i + t * (q i - p i) := by intro t i; simp [L]
  have hLc : Continuous L := by fun_prop
  set S : Set ℝ := Set.Icc 0 1 ∩ ⋃ l : Fin k, ⋃ (_ : l ≠ i), {t | dist (L t) (c l) ≤ 1}
  have hUcl : IsClosed (⋃ l : Fin k, ⋃ (_ : l ≠ i), {t | dist (L t) (c l) ≤ 1}) :=
    isClosed_iUnion_of_finite fun l => isClosed_iUnion_of_finite fun _ =>
      isClosed_le (hLc.dist continuous_const) continuous_const
  have hSc : IsCompact S := isCompact_Icc.inter_right hUcl
  have hmemS : ∀ t, t ∈ S ↔ t ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ l, l ≠ i ∧ dist (L t) (c l) ≤ 1 := by
    intro t; simp [S]
  have hL0 : L 0 = p := by simp [L]
  have hL1 : L 1 = q := by simp [L]
  have hSn : S.Nonempty :=
    ⟨1, (hmemS 1).2 ⟨⟨zero_le_one, le_rfl⟩, j, hji, by simpa only [hL1] using hqn⟩⟩
  obtain ⟨τ, hτS, hτmin⟩ := hSc.exists_isMinOn hSn continuous_id.continuousOn
  obtain ⟨hτI, f, hfi, hzf⟩ := (hmemS τ).1 hτS
  set z := L τ with hzdef
  have hzeroBall (h0 : (0 : ℝ) = τ) (l : Fin k) (hl : dist z (c l) ≤ 1) :
      dist p (c l) ≤ 1 := by
    have hz0 : z = p := (congrArg L h0).symm.trans hL0
    rw [← hz0]
    exact hl
  have hfirst : ∀ t ∈ Set.Icc (0 : ℝ) τ, ∀ l, l ≠ i →
      dist (L t) (c l) ≤ 1 → t = τ := by
    intro t ht l hli hb
    have htS : t ∈ S := (hmemS t).2 ⟨⟨ht.1, ht.2.trans hτI.2⟩, l, hli, hb⟩
    exact le_antisymm ht.2 (hτmin htS)
  have hz1 : z 1 = p 1 + τ * (Y - p 1) := by rw [hzdef, hLi, hq1]
  have hpd : dist p (c i) = 1 := by
    have hs' := pc_dist_sq p (c i)
    rw [hp0, hp1] at hs'
    have hsq : dist p (c i) ^ 2 = 1 := by rw [hs']; ring
    have hm : (dist p (c i) - 1) * (dist p (c i) + 1) = 0 := by nlinarith only [hsq]
    rcases mul_eq_zero.mp hm with h | h
    · linarith only [h]
    · linarith only [h, dist_nonneg (x := p) (y := c i)]
  have htop : ∀ l, l ≠ i → dist p (c l) ≤ 1 → c l 0 = p 0 ∧ c l 1 = p 1 + 1 := by
    intro l hli hl
    obtain ⟨hx, hy⟩ := pc_two_balls hpd.le hl (hsep i l (Ne.symm hli))
    exact ⟨by linarith only [hx, hp0], by linarith only [hy, hp1]⟩
  have hclear : ∀ l, l ≠ i → l ≠ f → ¬ dist z (c l) ≤ 1 := by
    intro l hli hlf hzl
    rcases eq_or_lt_of_le hτI.1 with h0 | hpos
    · obtain ⟨fx, fy⟩ := htop f hfi (hzeroBall h0 f hzf)
      obtain ⟨lx, ly⟩ := htop l hli (hzeroBall h0 l hzl)
      have hs' := pc_sep_sq (hsep f l (Ne.symm hlf))
      rw [fx, fy, lx, ly] at hs'
      norm_num at hs'
    · obtain ⟨m0, m1⟩ := pc_two_balls hzf hzl (hsep f l (Ne.symm hlf))
      have hx : z 0 - p 0 = τ * (c j 0 + s - p 0) := by
        rw [hzdef, hLi, hq0]
        ring
      have hy : z 1 - p 1 = τ * (Y - p 1) := by rw [hz1]; ring
      apply hsbad
      rw [Finset.mem_image]
      refine ⟨(f, l), Finset.mem_univ _, ?_⟩
      show ((c f 0 + c l 0) / 2 - p 0) * (Y - p 1) / ((c f 1 + c l 1) / 2 - p 1)
        - c j 0 + p 0 = s
      rw [← m0, ← m1, hx, hy]
      field_simp [hpos.ne', (sub_pos.mpr hYp).ne']
      ring
  have hheight := pc_vertical hzf
  have hzY : z 1 ≤ Y := by
    rw [hz1]
    have hm := mul_le_mul_of_nonneg_right hτI.2 (sub_nonneg.mpr hYp.le)
    linarith only [hm]
  have hfHigh : c i 1 < c f 1 := by
    rcases eq_or_lt_of_le hτI.1 with h0 | hpos
    · have hf := (htop f hfi (hzeroBall h0 f hzf)).2
      linarith only [hf, hp1]
    · have hzp : p 1 < z 1 := by
        rw [hz1]
        have := mul_pos hpos (sub_pos.mpr hYp)
        linarith only [this]
      linarith only [hheight.1, hzp, hp1]
  have hpf : 1 ≤ dist p (c f) := by
    have hs' := hsep i f (Ne.symm hfi)
    have ht := dist_triangle (c i) p (c f)
    rw [dist_comm (c i) p, hpd] at ht
    linarith only [hs', ht]
  have hzSphere : dist z (c f) = 1 := by
    have hcont : Continuous (fun t => dist (L t) (c f)) := hLc.dist continuous_const
    obtain ⟨t, ht, htf⟩ := intermediate_value_Icc' hτI.1 hcont.continuousOn
      (show (1 : ℝ) ∈ Set.Icc (dist (L τ) (c f)) (dist (L 0) (c f)) by
        rw [hL0]
        exact ⟨hzf, hpf⟩)
    have htau := hfirst t ht f hfi htf.le
    simpa only [htau] using htf
  have hzp : z - p = τ • (q - p) := by
    rw [hzdef]
    simp [L]
  have hdzp : dist z p ≤ dist q p := by
    rw [dist_eq_norm, dist_eq_norm, hzp, norm_smul, Real.norm_of_nonneg hτI.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hτI.2
  have hdist : dist (c f) (c i) ≤ dist (c j) (c i) + 4 := by
    have t1 := dist_triangle (c f) z (c i)
    have t2 := dist_triangle z p (c i)
    have t3 := dist_triangle q (c j) p
    have t4 := dist_triangle (c j) (c i) p
    rw [dist_comm (c f) z] at t1
    have hip : dist (c i) p = 1 := by rw [dist_comm]; exact hpd
    linarith only [t1, t2, t3, t4, hzSphere, hpd, hip, hdzp, hqn]
  refine ⟨f, hfi, hfHigh, by linarith only [hheight.2, hzY], hdist, p, Metric.mem_sphere.2 hpd, z,
    Metric.mem_sphere.2 hzSphere, fun l hli hlf => ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro w ⟨hw, hwb⟩
  obtain ⟨σ, hσ, hwσ⟩ := pc_segment_parameter p z w hw
  have hwL : w = L (σ * τ) := by rw [hwσ, hzp, smul_smul]
  have hwb' : dist (L (σ * τ)) (c l) ≤ 1 := by
    rw [← hwL]
    exact Metric.mem_closedBall.1 hwb
  have htI : σ * τ ∈ Set.Icc (0 : ℝ) τ := by
    refine ⟨mul_nonneg hσ.1 hτI.1, ?_⟩
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hσ.2 hτI.1
  have htau := hfirst (σ * τ) htI l hli hwb'
  rw [htau] at hwb'
  exact hclear l hli hlf hwb'

/-- **F3 for a higher robot**: if some robot `j` is above robot `i`, then `i` sees a robot strictly
above it and less than `2` above `j`, within `dist (c j) (c i) + 4`. -/
theorem sees_up_of_above {k : ℕ} (c : Fin k → P) (hsep : ∀ a b, a ≠ b → 2 ≤ dist (c a) (c b))
    (i j : Fin k) (hji : j ≠ i) (hij : c i 1 < c j 1) :
    ∃ f, f ≠ i ∧ c i 1 < c f 1 ∧ c f 1 < c j 1 + 2 ∧ dist (c f) (c i) ≤ dist (c j) (c i) + 4 ∧
      SeesFatBoundary c i f := by
  set M := max (c i 1 + 1) (c j 1 - 1) with hM
  have hM1 : c i 1 + 1 ≤ M := le_max_left _ _
  have hM2 : c j 1 - 1 ≤ M := le_max_right _ _
  have hM3 : M < c j 1 + 1 := max_lt (by linarith only [hij]) (by linarith only)
  obtain ⟨f, hfi, h1, h2, h3, h4⟩ := sees_up c hsep i j hji ((M + (c j 1 + 1)) / 2)
    (by linarith only [hM1, hij]) (by rw [abs_sub_lt_iff]; constructor <;> linarith only [hM2, hM3])
  exact ⟨f, hfi, h1, by linarith only [h2, hM3], h3, h4⟩

/-! ## Rule level: outward moves of an end (#3405 gap) -/

/-- Every seen robot not below the line `Y`, or showing a pivot colour, is strictly on the
side `-e` of `p`. -/
def Inward (e Y : ℝ) (p : P) (O : Finset (P × Col)) : Prop :=
  ∀ x ∈ oth p O, (Y ≤ x.1 1 ∨ x.2 ∈ candFam ∪ pivFam) → e * (x.1 0 - p 0) < 0

/-- A seen robot not below `Y` that is below `p` or shows a pivot colour. -/
def Witness (Y : ℝ) (p : P) (O : Finset (P × Col)) : Prop :=
  ∃ x ∈ oth p O, Y ≤ x.1 1 ∧ (x.1 1 < p 1 ∨ x.2 ∈ candFam ∪ pivFam)

/-- **The pseudo-positive direction points outward.** -/
theorem hSide_inward {e Y : ℝ} (he : e = 1 ∨ e = -1) {p : P} {O : Finset (P × Col)}
    (hin : Inward e Y p O) (hw : Witness Y p O) : hSide p O = e := by
  obtain ⟨w, hwo, hwY, hwc⟩ := hw
  unfold hSide
  by_cases hc : (candS p O).Nonempty
  · rw [ite_eq_left hc]
    have memc : ∀ x ∈ candS p O, e * (x.1 0 - p 0) < 0 := fun x hx => by
      obtain ⟨ho, hcol⟩ := Finset.mem_filter.1 hx
      exact hin x ho (Or.inr (Finset.mem_union.2 hcol))
    by_cases h2 : ∃ x ∈ candS p O, x.1 0 < p 0
    · rw [ite_eq_left h2]
      obtain ⟨x, hx, hlt⟩ := h2
      rcases he with rfl | rfl
      · rfl
      · have := memc x hx; linarith
    · rw [ite_eq_right h2]
      obtain ⟨x, hx⟩ := hc
      rcases he with rfl | rfl
      · exact absurd ⟨x, hx, by linarith [memc x hx]⟩ h2
      · rfl
  · rw [ite_eq_right hc]
    have hwb : w ∈ belowS p O := by
      rcases hwc with h | h
      · exact Finset.mem_filter.2 ⟨hwo, h⟩
      · exact absurd ⟨w, Finset.mem_filter.2 ⟨hwo, Finset.mem_union.1 h⟩⟩ hc
    have hbn : (belowS p O).Nonempty := ⟨w, hwb⟩
    have hYl : Y ≤ hl2Y p O := by
      unfold hl2Y; rw [dite_eq_left hbn]
      exact hwY.trans (Finset.le_sup' (fun x : P × Col => x.1 1) hwb)
    have memh : ∀ x ∈ hl2S p O, e * (x.1 0 - p 0) < 0 := fun x hx => by
      obtain ⟨hb, hy⟩ := Finset.mem_filter.1 hx
      exact hin x (Finset.mem_filter.1 hb).1 (Or.inl (hy ▸ hYl))
    have hhn : (hl2S p O).Nonempty := by
      obtain ⟨x, hx, hxe⟩ := Finset.exists_mem_eq_sup' hbn (fun x : P × Col => x.1 1)
      exact ⟨x, Finset.mem_filter.2 ⟨hx, by unfold hl2Y; rw [dite_eq_left hbn]; exact hxe.symm⟩⟩
    by_cases h3 : ∃ x ∈ hl2S p O, |x.1 0 - p 0| = hl2Far p O ∧ p 0 < x.1 0
    · rw [ite_eq_left h3]
      obtain ⟨x, hx, -, hlt⟩ := h3
      rcases he with rfl | rfl
      · linarith [memh x hx]
      · rfl
    · rw [ite_eq_right h3]
      rcases he with rfl | rfl
      · rfl
      · obtain ⟨x, hx, hxe⟩ := Finset.exists_mem_eq_sup' hhn (fun x : P × Col => |x.1 0 - p 0|)
        exact absurd ⟨x, hx, by unfold hl2Far; rw [dite_eq_left hhn]; exact hxe.symm,
          by linarith [memh x hx]⟩ h3

theorem hDest_x (p : P) (O : Finset (P × Col)) :
    hDest p O 0 = p 0 + hSide p O *
      (8 * ((oth p O).card : ℝ) * (⌈farD p O + (p 1 - hl2Y p O)⌉₊ : ℝ)) := by
  simp [hDest]

/-- **Outward horizontal move.** -/
theorem hDest_dir {e Y : ℝ} (he : e = 1 ∨ e = -1) {p : P} {O : Finset (P × Col)}
    (hin : Inward e Y p O) (hw : Witness Y p O) : 0 ≤ e * (hDest p O 0 - p 0) := by
  rw [hDest_x, hSide_inward he hin hw]
  have hD : 0 ≤ 8 * ((oth p O).card : ℝ) * (⌈farD p O + (p 1 - hl2Y p O)⌉₊ : ℝ) := by positivity
  rcases he with rfl | rfl <;> nlinarith

/-- **The horizontal gap** (#3405): the horizontal target is at least `14` outward of some
seen robot not below `Y`. -/
theorem hDest_gap {e Y : ℝ} (he : e = 1 ∨ e = -1) {p : P} {O : Finset (P × Col)}
    (hin : Inward e Y p O) (hw : Witness Y p O) (hsep : ∀ x ∈ oth p O, 2 ≤ dist x.1 p) :
    ∃ x ∈ oth p O, Y ≤ x.1 1 ∧ 14 ≤ e * (hDest p O 0 - x.1 0) := by
  obtain ⟨w, hwo, hwY, hwc⟩ := hw
  refine ⟨w, hwo, hwY, ?_⟩
  have hcl := hDest_clearance p O w hwo (hsep w hwo) (pc_abs_x w.1 p)
  have hd := hDest_dir he hin ⟨w, hwo, hwY, hwc⟩
  have hi := hin w hwo (Or.inl hwY)
  rcases he with rfl | rfl
  · rw [abs_of_pos (by linarith)] at hcl; linarith
  · rw [abs_of_neg (by linarith)] at hcl; linarith

theorem incl_sin (p : P) (O : Finset (P × Col)) (κ : ℝ) : 0 ≤ Real.sin (inclAngle p O κ) := by
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · unfold inclAngle; split_ifs
    · exact div_nonneg (Real.arccos_nonneg _) (by norm_num)
    · positivity
  · unfold inclAngle; split_ifs
    · linarith [Real.arccos_le_pi (Real.sqrt (1 - ((awayS p O κ).sup' ‹_›
        (fun x => (x.1 1 - p 1) / dist x.1 p)) ^ 2)), Real.pi_pos]
    · linarith [Real.pi_pos]

/-- **Outward vertical move** of a corner: inclined away from a touching line-mate. -/
theorem vDest_dir {e : ℝ} (he : e = 1 ∨ e = -1) {p : P} {O : Finset (P × Col)}
    (hl : ∀ x ∈ lineS p O, e * (x.1 0 - p 0) < 0) : 0 ≤ e * (vDest p O 0 - p 0) := by
  have hs := incl_sin p O
  have hc : (0 : ℝ) ≤ (⌈nearD p O⌉₊ : ℝ) := by positivity
  unfold vDest
  split_ifs with h1 h2
  · obtain ⟨x, hx, -, hlt⟩ := h2
    have hxl := hl x hx
    simp only [inclPt]
    rcases he with rfl | rfl
    · linarith
    · simp; nlinarith [hs 1]
  · obtain ⟨x, hx, hd⟩ := h1
    have hxl := hl x hx
    simp only [inclPt]
    rcases he with rfl | rfl
    · simp; nlinarith [hs (-1)]
    · exact absurd ⟨x, hx, hd, by linarith⟩ h2
  · simp


/-- The colours of an end before the first ready time. -/
def EndCol (c : Col) : Prop :=
  c = cOff ∨ c = cCand ∨ c = cVmove ∨ c = cHmove ∨ c = cAmove ∨ c = cPivot

/-- `horizontal move`, `align move` and `pivot` keep the `x` of the robot. -/
theorem x_fixed (p : P) (col : Col) (O : Finset (P × Col))
    (hc : col = cHmove ∨ col = cAmove ∨ col = cPivot) : (bRule p col O).2 0 = p 0 := by
  rcases hc with rfl | rfl | rfl
  all_goals simp (config := {decide := true}) only [bRule, ite_true, ite_false]
  · unfold hmoveRule; split_ifs <;> simp
  · unfold pivotRule; split_ifs <;> rfl

/-- `off` and `cand` never output `horizontal move`, `align move` or `pivot` (no two pivots). -/
theorem off_cand_out (p : P) (col : Col) (O : Finset (P × Col)) (hc : col = cOff ∨ col = cCand)
    (hno : ¬ TwoPiv O) :
    (bRule p col O).1 ≠ cHmove ∧ (bRule p col O).1 ≠ cAmove ∧ (bRule p col O).1 ≠ cPivot := by
  have hno' : ¬ (TwoPiv O ∧ p 1 < pY O) := fun h => hno h.1
  rcases hc with rfl | rfl
  · simp (config := {decide := true}) only [bRule, ite_true, ite_false]
    unfold offRule; rw [ite_eq_right hno']
    unfold selectRule markCol
    split_ifs <;> (dsimp only; decide)
  · simp (config := {decide := true}) only [bRule, ite_true, ite_false]
    unfold candRule; split_ifs <;> (dsimp only; decide)

/-- `vertical move` outputs `horizontal move` towards `hDest`. -/
theorem vmove_out (p : P) (O : Finset (P × Col)) : bRule p cVmove O = (cHmove, hDest p O) := by
  exact MobilityMatters.Survey.MutualVisibility.Shared.b_vmove p O

/-- **Outward move of an end** (rule level, every colour of an end). -/
theorem end_dir {e Y : ℝ} (he : e = 1 ∨ e = -1) {p : P} {O : Finset (P × Col)} {col : Col}
    (hcol : EndCol col) (hpY : Y ≤ p 1) (hin : Inward e Y p O) (hno : ¬ TwoPiv O)
    (hw : col = cVmove → Witness Y p O) : 0 ≤ e * ((bRule p col O).2 0 - p 0) := by
  have hl : ∀ x ∈ lineS p O, e * (x.1 0 - p 0) < 0 := fun x hx => by
    obtain ⟨ho, hy⟩ := Finset.mem_filter.1 hx
    exact hin x ho (Or.inl (hy ▸ hpY))
  have hno' : ¬ (TwoPiv O ∧ p 1 < pY O) := fun h => hno h.1
  rcases hcol with rfl | rfl | rfl | h
  · simp (config := {decide := true}) only [bRule, ite_true, ite_false]
    unfold offRule; rw [ite_eq_right hno']
    unfold selectRule
    split_ifs <;> first | exact vDest_dir he hl | simp
  · simp (config := {decide := true}) only [bRule, ite_true, ite_false]
    unfold candRule
    split_ifs <;> first | exact vDest_dir he hl | simp
  · rw [vmove_out]; exact hDest_dir he hin (hw rfl)
  · rw [x_fixed p col O h]; simp

/-! ### The frame flip -/

theorem flip_apply0 (σ : ℝ) (v : P) : flipX σ v 0 = σ * v 0 := by simp [flipX]
theorem flip_apply1 (σ : ℝ) (v : P) : flipX σ v 1 = v 1 := by simp [flipX]

theorem flip_inj {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {u v : P} (h : flipX σ u = flipX σ v) : u = v := by
  rw [← Bridge.fb_flip_flip hσ u, h, Bridge.fb_flip_flip hσ v]

theorem sq_sigma {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : σ * σ = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

theorem flip_dist {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (u v : P) :
    dist (flipX σ u) (flipX σ v) = dist u v := by
  have h1 := pc_dist_sq (flipX σ u) (flipX σ v)
  have h2 := pc_dist_sq u v
  rw [flip_apply0, flip_apply0, flip_apply1, flip_apply1] at h1
  have hs := sq_sigma hσ
  have he : dist (flipX σ u) (flipX σ v) ^ 2 = dist u v ^ 2 := by
    rw [h1, h2]; ring_nf; rw [show σ ^ 2 = σ * σ by ring, hs]; ring
  have hm : (dist (flipX σ u) (flipX σ v) - dist u v) *
      (dist (flipX σ u) (flipX σ v) + dist u v) = 0 := by nlinarith only [he]
  rcases mul_eq_zero.mp hm with h | h
  · linarith
  · have := dist_nonneg (x := flipX σ u) (y := flipX σ v)
    have := dist_nonneg (x := u) (y := v)
    linarith

/-- The flipped view. -/
def flipO (σ : ℝ) (O : Finset (P × Col)) : Finset (P × Col) :=
  O.image (fun x => (flipX σ x.1, x.2))

theorem oth_flip {σ : ℝ} (_hσ : σ = 1 ∨ σ = -1) {p : P} {O : Finset (P × Col)} {x' : P × Col}
    (h : x' ∈ oth (flipX σ p) (flipO σ O)) : ∃ x ∈ oth p O, x' = (flipX σ x.1, x.2) := by
  obtain ⟨hx, hne⟩ := Finset.mem_filter.1 h
  obtain ⟨x, hxO, rfl⟩ := Finset.mem_image.1 hx
  exact ⟨x, Finset.mem_filter.2 ⟨hxO, fun he => hne (by rw [he])⟩, rfl⟩

theorem oth_flip' {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {p : P} {O : Finset (P × Col)} {x : P × Col}
    (h : x ∈ oth p O) : (flipX σ x.1, x.2) ∈ oth (flipX σ p) (flipO σ O) := by
  obtain ⟨hx, hne⟩ := Finset.mem_filter.1 h
  exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨x, hx, rfl⟩, fun he => hne (flip_inj hσ he)⟩

theorem inward_flip {σ e Y : ℝ} (hσ : σ = 1 ∨ σ = -1) {p : P} {O : Finset (P × Col)}
    (h : Inward e Y p O) : Inward (σ * e) Y (flipX σ p) (flipO σ O) := by
  intro x' hx' hc
  obtain ⟨x, hx, rfl⟩ := oth_flip hσ hx'
  have := h x hx (by simpa only [flip_apply1] using hc)
  simp only [flip_apply0]
  have hs := sq_sigma hσ
  nlinarith

theorem witness_flip {σ Y : ℝ} (hσ : σ = 1 ∨ σ = -1) {p : P} {O : Finset (P × Col)}
    (h : Witness Y p O) : Witness Y (flipX σ p) (flipO σ O) := by
  obtain ⟨x, hx, hY, hc⟩ := h
  exact ⟨_, oth_flip' hσ hx, by simpa only [flip_apply1] using hY,
    by simpa only [flip_apply1] using hc⟩

theorem gRule_eq (σ : ℝ) (p : P) (col : Col) (O : Finset (P × Col)) :
    gRule σ p col O = ((bRule (flipX σ p) col (flipO σ O)).1,
      flipX σ (bRule (flipX σ p) col (flipO σ O)).2) := rfl

/-- **Outward move of an end** (global coordinates). -/
theorem g_end_dir {σ e Y : ℝ} (hσ : σ = 1 ∨ σ = -1) (he : e = 1 ∨ e = -1) {p : P}
    {O : Finset (P × Col)} {col : Col} (hcol : EndCol col) (hpY : Y ≤ p 1)
    (hin : Inward e Y p O) (hno : ¬ TwoPiv (flipO σ O)) (hw : col = cVmove → Witness Y p O) :
    0 ≤ e * ((gRule σ p col O).2 0 - p 0) := by
  have hse : σ * e = 1 ∨ σ * e = -1 := by
    rcases hσ with rfl | rfl <;> rcases he with rfl | rfl <;> norm_num
  have h := end_dir hse hcol (by rwa [flip_apply1]) (inward_flip hσ hin) hno
    (fun hv => witness_flip hσ (hw hv))
  rw [gRule_eq, flip_apply0]
  rw [flip_apply0] at h
  rcases hσ with rfl | rfl <;> linarith

/-- `x` kept (global coordinates). -/
theorem g_x_fixed {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (col : Col) (O : Finset (P × Col))
    (hc : col = cHmove ∨ col = cAmove ∨ col = cPivot) : (gRule σ p col O).2 0 = p 0 := by
  rw [gRule_eq, flip_apply0, x_fixed _ _ _ hc, flip_apply0, ← mul_assoc, sq_sigma hσ, one_mul]

/-- **The horizontal gap** (global coordinates). -/
theorem g_hDest_gap {σ e Y : ℝ} (hσ : σ = 1 ∨ σ = -1) (he : e = 1 ∨ e = -1) {p : P}
    {O : Finset (P × Col)} (hin : Inward e Y p O) (hw : Witness Y p O)
    (hsep : ∀ x ∈ oth p O, 2 ≤ dist x.1 p) :
    (gRule σ p cVmove O).1 = cHmove ∧
      ∃ x ∈ oth p O, Y ≤ x.1 1 ∧ 14 ≤ e * ((gRule σ p cVmove O).2 0 - x.1 0) := by
  have hse : σ * e = 1 ∨ σ * e = -1 := by
    rcases hσ with rfl | rfl <;> rcases he with rfl | rfl <;> norm_num
  have hsep' : ∀ x' ∈ oth (flipX σ p) (flipO σ O), 2 ≤ dist x'.1 (flipX σ p) := by
    intro x' hx'
    obtain ⟨x, hx, rfl⟩ := oth_flip hσ hx'
    rw [flip_dist hσ]; exact hsep x hx
  obtain ⟨x', hx', hY, hg⟩ := hDest_gap hse (inward_flip hσ hin) (witness_flip hσ hw) hsep'
  obtain ⟨x, hx, rfl⟩ := oth_flip hσ hx'
  refine ⟨by rw [gRule_eq, vmove_out], x, hx, by simpa only [flip_apply1] using hY, ?_⟩
  rw [gRule_eq, vmove_out, flip_apply0]
  simp only [flip_apply0] at hg
  dsimp only
  rcases hσ with rfl | rfl <;> linarith


/-! ## Run level: the ends of the topmost line move outward (#3405 gap from the history) -/

theorem point_ext {u v : P} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v :=
  MobilityMatters.Survey.MutualVisibility.Shared.PtExt.pt_ext h0 h1

/-- `c` is the end of the topmost start line `Y` on the side `e`. -/
def Ext {k : ℕ} (inst : PlaneInstance k) (Y e : ℝ) (c : Fin k) : Prop :=
  inst.start c 1 = Y ∧
    ∀ l, inst.start l 1 = Y → l ≠ c → e * (inst.start l 0 - inst.start c 0) < 0

/-- **Outward clause** of the end `c` (side `e`) at `s`. -/
def XA {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (e : ℝ) (c : Fin k)
    (s : ℕ) : Prop :=
  0 ≤ e * (r.posAt s c 0 - inst.start c 0) ∧
    ∀ y : P, (r.state s).phase c = .moving y → 0 ≤ e * (y 0 - r.posAt s c 0)

/-- **Gap clause** of the end `c` against the other end `o` at `s`: after its horizontal move
its final `x` is at least `14` outward of `o`. -/
def XB {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (e : ℝ) (c o : Fin k)
    (s : ℕ) : Prop :=
  (colAt r s c = cHmove ∨ colAt r s c = cAmove ∨ colAt r s c = cPivot) →
    ∃ X : ℝ, 14 ≤ e * (X - r.posAt s o 0) ∧
      (∀ y : P, (r.state s).phase c = .moving y → y 0 = X) ∧
      ((∀ y : P, (r.state s).phase c ≠ .moving y) → r.posAt s c 0 = X)

theorem xa_step {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) {e : ℝ}
    {c : Fin k} {s : ℕ} (h : XA r e c s) : 0 ≤ e * (r.posAt (s + 1) c 0 - r.posAt s c 0) := by
  rcases si_cases (r.state s) (r.adv s) (r.ev s) c (r.state (s + 1)) rfl with
      ⟨hc1, -⟩ | ⟨-, -, hc1, -⟩ | ⟨-, a, cf, -, hc1, -⟩ | ⟨y, q, -, hph0, hon, hc1, -⟩ |
        ⟨y, -, hph0, hc1, -⟩
  · have e1 : r.posAt (s + 1) c = r.posAt s c := congrArg (fun x => x.1.1) hc1
    rw [e1]; simp
  · have e1 : r.posAt (s + 1) c = r.posAt s c := congrArg (fun x => x.1.1) hc1
    rw [e1]; simp
  · have e1 : r.posAt (s + 1) c = r.posAt s c := hc1
    rw [e1]; simp
  · change P at y
    have e1 : r.posAt (s + 1) c = q := hc1
    have hseg : q ∈ segment ℝ (r.posAt s c) y := hon
    obtain ⟨u, v, hu, hv, huv, rfl⟩ := hseg
    rw [e1]
    change 0 ≤ e * ((u * r.posAt s c 0 + v * y 0) - r.posAt s c 0)
    have hy := h.2 y hph0
    have hq : e * ((u * r.posAt s c 0 + v * y 0) - r.posAt s c 0) =
        v * (e * (y 0 - r.posAt s c 0)) := by
      rw [show u = 1 - v by linarith]; ring
    rw [hq]; exact mul_nonneg hv hy
  · have e1 : r.posAt (s + 1) c = y := hc1
    rw [e1]; exact h.2 y hph0

theorem xa_mono {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) {e : ℝ}
    {c : Fin k} {m : ℕ} : ∀ s, m ≤ s → (∀ u, m ≤ u → u < s → XA r e c u) →
      0 ≤ e * (r.posAt s c 0 - r.posAt m c 0) := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => intro _; simp
  | succ s hms ih =>
    intro h
    have h1 := ih (fun u hu hus => h u hu (by omega))
    have h2 := xa_step r (h s hms (by omega))
    linarith

theorem col_keep {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (s : ℕ)
    (c : Fin k) (h : r.ev s ≠ .compute c) : colAt r (s + 1) c = colAt r s c := by
  by_contra hne
  exact h (EntryLook.el_col (r.state s) (r.adv s) (r.ev s) c hne).1

theorem oth_view {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {m : ℕ}
    {c : Fin k} {x : P × Col} (h : x ∈ oth (r.posAt m c) (viewAt r m c)) :
    ∃ j, j ≠ c ∧ x = (r.posAt m j, colAt r m j) := by
  obtain ⟨hv, hne⟩ := Finset.mem_filter.1 h
  obtain ⟨j, -, rfl⟩ := (Bridge.fb_mem_gviewF _ _ _).mp hv
  exact ⟨j, fun hj => hne (by subst hj; rfl), rfl⟩

theorem view_oth {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (m : ℕ)
    (c j : Fin k) (hj : j ≠ c) (hs : SeesFatBoundary (r.posAt m) c j)
    (hsep : 2 ≤ dist (r.posAt m j) (r.posAt m c)) :
    (r.posAt m j, colAt r m j) ∈ oth (r.posAt m c) (viewAt r m c) := by
  refine Finset.mem_filter.2 ⟨(Bridge.fb_mem_gviewF _ _ _).2 ⟨j, Or.inr ⟨hj, hs⟩, rfl⟩, ?_⟩
  intro he
  dsimp only at he
  rw [he, dist_self] at hsep
  norm_num at hsep

/-- **What an end knows at its *Look*** before the first ready time. -/
theorem look_facts {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (Y e : ℝ) (c o : Fin k) (hco : c ≠ o) (hExc : Ext inst Y e c) (hExo : Ext inst Y (-e) o)
    (htop : ∀ i, inst.start i 1 ≤ Y) (m : ℕ) (hG : G inst r Y c o m) (hInv : Inv r m)
    (hnr : ¬ ReadyS1 r m) (hXc : XA r e c m) (hXo : XA r (-e) o m) :
    Inward e Y (r.posAt m c) (viewAt r m c) ∧ Y ≤ r.posAt m c 1 ∧ EndCol (colAt r m c) ∧
      (∀ σ, ¬ TwoPiv (flipO σ (viewAt r m c))) ∧
      (∀ x ∈ oth (r.posAt m c) (viewAt r m c), 2 ≤ dist x.1 (r.posAt m c)) ∧
      ((r.state m).phase c = .idle → colAt r m c = cVmove →
        Witness Y (r.posAt m c) (viewAt r m c)) := by
  have hsep := sep_of_inv r m hInv
  have hne : ∀ j, j ≠ c → j ≠ o → (colAt r m j = cOff ∨ colAt r m j = cMid) ∧
      r.posAt m j = inst.start j := fun j h1 h2 => ⟨((hG j).1 h1 h2).1, ((hG j).1 h1 h2).2.1⟩
  have hlow : ∀ j, j ≠ c → j ≠ o → r.posAt m j 1 ≤ Y := fun j h1 h2 => by
    rw [(hne j h1 h2).2]; exact htop j
  have hoY : Y ≤ r.posAt m o 1 := by
    rcases (hG o).2 (Or.inr rfl) with ⟨-, hp, -⟩ | ⟨-, hy, -⟩ | ⟨-, hy, -⟩
    · rw [hp, hExo.1]
    · exact hy
    · linarith
  refine ⟨?_, ?_, ?_, fun σ => g_no_two hG htop hnr c σ, ?_, ?_⟩
  · intro x hx hcond
    obtain ⟨j, hjc, rfl⟩ := oth_view hx
    dsimp only at hcond ⊢
    by_cases hjo : j = o
    · subst hjo
      have h1 := hXo.1
      have h2 := hXc.1
      have h3 := hExc.2 j hExo.1 hjc
      nlinarith
    · obtain ⟨hcol, hp⟩ := hne j hjc hjo
      have hY : Y ≤ inst.start j 1 := by
        rcases hcond with h | h
        · rwa [hp] at h
        · rcases hcol with e1 | e1 <;> rw [e1] at h <;> exact absurd h (by decide)
      have h3 := hExc.2 j (le_antisymm (htop j) hY) hjc
      have h2 := hXc.1
      rw [hp]
      nlinarith
  · rcases (hG c).2 (Or.inl rfl) with ⟨-, hp, -⟩ | ⟨-, hy, -⟩ | ⟨-, hy, -⟩
    · rw [hp, hExc.1]
    · exact hy
    · linarith
  · rcases (hG c).2 (Or.inl rfl) with ⟨h | h, -⟩ | ⟨h, -⟩ | ⟨h | h | h, -⟩ <;> unfold EndCol <;>
      simp [h]
  · intro x hx
    obtain ⟨j, hjc, rfl⟩ := oth_view hx
    exact hsep j c hjc
  · intro hidle hv
    have hcy : Y + 8 < r.posAt m c 1 := by
      rcases (hG c).2 (Or.inl rfl) with ⟨h | h, -⟩ | ⟨-, -, -, h | h⟩ | ⟨h | h | h, -⟩
      all_goals first
        | (rw [hv] at h; exact absurd h (by decide))
        | (obtain ⟨y, hy, -⟩ := h; rw [hidle] at hy; cases hy)
        | exact h.2
    by_cases hoh : Y + 2 < r.posAt m o 1
    · have hs := MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1AlignSight.al_sight
        (r.posAt m) c o hco Y (by linarith) hoh (fun j h1 h2 => hlow j h1 h2)
      refine ⟨_, view_oth r m c o hco.symm hs (hsep o c hco.symm), hoY, Or.inr ?_⟩
      dsimp only
      rcases (hG o).2 (Or.inr rfl) with ⟨-, hp, -⟩ | ⟨h, -⟩ | ⟨h | h | h, -⟩
      · rw [hp, hExo.1] at hoh; linarith
      all_goals rw [h]; decide
    · push Not at hoh
      obtain ⟨f, hfc, hfo, hs⟩ := sees_line (r.posAt m) hsep c o (by linarith)
      refine ⟨_, view_oth r m c f hfc hs (hsep f c hfc), by dsimp only; linarith, Or.inl ?_⟩
      dsimp only
      by_cases hf : f = o
      · subst hf; linarith
      · linarith [hlow f hfc hf]


/-- **One step of the outward and gap clauses** of the end `c` (side `e`); the other end `o` is
on the side `f = -e`.  Stale *Compute*s use the clauses at their *Look* time `m < s`. -/
theorem xi_step {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    (Y e f : ℝ) (he : e = 1 ∨ e = -1) (hf : f = -e) (c o : Fin k) (hco : c ≠ o)
    (hExc : Ext inst Y e c) (hExo : Ext inst Y f o) (htop : ∀ i, inst.start i 1 ≤ Y)
    (T : ℕ) (hG : ∀ u ≤ T, G inst r Y c o u) (hInv : ∀ u ≤ T, Inv r u)
    (hnr : ∀ u < T, ¬ ReadyS1 r u) (s : ℕ) (hs : s + 1 ≤ T)
    (ih : ∀ u ≤ s, XA r e c u ∧ XB r e c o u ∧ XA r f o u) :
    XA r e c (s + 1) ∧ XB r e c o (s + 1) := by
  subst hf
  obtain ⟨hA, hB, hAo⟩ := ih s le_rfl
  have hstep := xa_step r hA
  have hostep := xa_step r hAo
  have hA1 : 0 ≤ e * (r.posAt (s + 1) c 0 - inst.start c 0) := by have := hA.1; nlinarith
  have hAo1 : 0 ≤ -e * (r.posAt (s + 1) o 0 - inst.start o 0) := by have := hAo.1; nlinarith
  have hgap1 : ∀ X, 14 ≤ e * (X - r.posAt s o 0) → 14 ≤ e * (X - r.posAt (s + 1) o 0) := by
    intro X hX; nlinarith
  rcases si_cases (r.state s) (r.adv s) (r.ev s) c (r.state (s + 1)) rfl with
      ⟨hc1, hp1⟩ | ⟨-, hidle, hc1, hp1⟩ | ⟨hev, a, cf, hph0, hc1, hp1⟩ |
        ⟨y, q, hev, hph0, hon, hc1, hp1⟩ | ⟨y, hev, hph0, hc1, hp1⟩
  · -- nothing happens to `c`
    have e1 : r.posAt (s + 1) c = r.posAt s c := congrArg (fun x => x.1.1) hc1
    have ec : colAt r (s + 1) c = colAt r s c := congrArg (fun x => x.1.2) hc1
    refine ⟨⟨hA1, fun y hy => ?_⟩, fun hc => ?_⟩
    · rw [e1]; exact hA.2 y (by rw [← hp1]; exact hy)
    · rw [ec] at hc
      obtain ⟨X, hX, hm, hn⟩ := hB hc
      refine ⟨X, hgap1 X hX, fun y hy => hm y (by rw [← hp1]; exact hy), fun h => ?_⟩
      rw [e1]; exact hn (fun y => by rw [← hp1]; exact h y)
  · -- *Look*
    have e1 : r.posAt (s + 1) c = r.posAt s c := congrArg (fun x => x.1.1) hc1
    have ec : colAt r (s + 1) c = colAt r s c := congrArg (fun x => x.1.2) hc1
    refine ⟨⟨hA1, fun y hy => by rw [hp1] at hy; cases hy⟩, fun hc => ?_⟩
    rw [ec] at hc
    obtain ⟨X, hX, -, hn⟩ := hB hc
    refine ⟨X, hgap1 X hX, fun y hy => (by rw [hp1] at hy; cases hy), fun _ => ?_⟩
    rw [e1]; exact hn (fun y hy => by rw [hidle] at hy; cases hy)
  · -- *Compute* on a snapshot of time `m`
    have e1 : r.posAt (s + 1) c = r.posAt s c := hc1
    obtain ⟨hcfp, σ, hσ, hcol1, hph1⟩ := Bridge.compute_gRule inst r d hadm s c a cf hev hph0
    obtain ⟨m, hms, -, hidle, -, rfl, hcolm, -⟩ :=
      snap_prefix r (fun _ => True) s c a cf (fun _ _ => trivial) hph0
    have hmT : m < T := by omega
    obtain ⟨hAm, -, hAom⟩ := ih m (by omega)
    obtain ⟨hin, hpY, hend, hno, hsepm, hwit⟩ := look_facts inst r Y e c o hco hExc hExo htop m
      (hG m (by omega)) (hInv m (by omega)) (hnr m hmT) hAm hAom
    have hp : r.posAt m c = r.posAt s c := hcfp
    have hph1' : (r.state (s + 1)).phase c =
        .moving (gRule σ (r.posAt m c) (colAt r m c) (viewAt r m c)).2 := hph1
    have hout : colAt r (s + 1) c =
        (bRule (flipX σ (r.posAt m c)) (colAt r m c) (flipO σ (viewAt r m c))).1 := hcol1
    have hdir : 0 ≤ e * ((gRule σ (r.posAt m c) (colAt r m c) (viewAt r m c)).2 0 -
        r.posAt m c 0) := g_end_dir hσ he hend hpY hin (hno σ) (fun hv => hwit hidle hv)
    refine ⟨⟨hA1, fun y' hy' => ?_⟩, fun hc => ?_⟩
    · rw [hph1'] at hy'; cases hy'
      rw [e1, ← hp]; exact hdir
    · by_cases hprev : colAt r m c = cHmove ∨ colAt r m c = cAmove ∨ colAt r m c = cPivot
      · obtain ⟨X, hX, -, hn⟩ := hB (by rw [hcolm]; exact hprev)
        have hpX : r.posAt s c 0 = X := hn (fun y hy => by rw [hph0] at hy; cases hy)
        refine ⟨X, hgap1 X hX, fun y' hy' => ?_, fun h => absurd hph1' (h _)⟩
        rw [hph1'] at hy'; cases hy'
        rw [g_x_fixed hσ _ _ _ hprev, hp, hpX]
      · have hv : colAt r m c = cVmove := by
          rcases hend with h | h | h | h | h | h
          · have := off_cand_out (flipX σ (r.posAt m c)) (colAt r m c) (flipO σ (viewAt r m c))
              (Or.inl h) (hno σ)
            rw [hout] at hc
            rcases hc with h' | h' | h'
            exacts [(this.1 h').elim, (this.2.1 h').elim, (this.2.2 h').elim]
          · have := off_cand_out (flipX σ (r.posAt m c)) (colAt r m c) (flipO σ (viewAt r m c))
              (Or.inr h) (hno σ)
            rw [hout] at hc
            rcases hc with h' | h' | h'
            exacts [(this.1 h').elim, (this.2.1 h').elim, (this.2.2 h').elim]
          · exact h
          · exact absurd (Or.inl h) hprev
          · exact absurd (Or.inr (Or.inl h)) hprev
          · exact absurd (Or.inr (Or.inr h)) hprev
        obtain ⟨-, x, hx, hxY, hg⟩ := g_hDest_gap hσ he hin (hwit hidle hv) hsepm
        obtain ⟨j, hjc, rfl⟩ := oth_view hx
        dsimp only at hxY hg
        have hj : 0 ≤ e * (r.posAt m j 0 - r.posAt (s + 1) o 0) := by
          by_cases hjo : j = o
          · subst hjo
            have := xa_mono r (s + 1) (by omega) (fun u hu hus => (ih u (by omega)).2.2)
              (m := m) (c := j)
            nlinarith
          · obtain ⟨-, hpj, -⟩ := (hG m (by omega) j).1 hjc hjo
            rw [hpj] at hxY ⊢
            have h3 := hExo.2 j (le_antisymm (htop j) hxY) hjo
            nlinarith
        refine ⟨(gRule σ (r.posAt m c) (colAt r m c) (viewAt r m c)).2 0, ?_,
          fun y' hy' => ?_, fun h => absurd hph1' (h _)⟩
        · rw [hv]; nlinarith
        · rw [hph1'] at hy'; cases hy'; rfl
  · -- *progress*
    change P at y
    have e1 : r.posAt (s + 1) c = q := hc1
    have ec : colAt r (s + 1) c = colAt r s c :=
      col_keep r s c (by rw [hev]; intro h; cases h)
    refine ⟨⟨hA1, fun y' hy' => ?_⟩, fun hc => ?_⟩
    · rw [hp1] at hy'; cases hy'
      have hseg : q ∈ segment ℝ (r.posAt s c) y := hon
      obtain ⟨u, v, hu, hv, huv, rfl⟩ := hseg
      rw [e1]
      change 0 ≤ e * (y 0 - (u * r.posAt s c 0 + v * y 0))
      have hy := hA.2 y hph0
      have hq : e * (y 0 - (u * r.posAt s c 0 + v * y 0)) = u * (e * (y 0 - r.posAt s c 0)) := by
        rw [show v = 1 - u by linarith]; ring
      rw [hq]; exact mul_nonneg hu hy
    · rw [ec] at hc
      obtain ⟨X, hX, hm, -⟩ := hB hc
      refine ⟨X, hgap1 X hX, fun y' hy' => ?_, fun h => absurd hp1 (h y)⟩
      rw [hp1] at hy'; cases hy'; exact hm y hph0
  · -- *arrive*
    change P at y
    have e1 : r.posAt (s + 1) c = y := hc1
    have ec : colAt r (s + 1) c = colAt r s c :=
      col_keep r s c (by rw [hev]; intro h; cases h)
    refine ⟨⟨hA1, fun y' hy' => by rw [hp1] at hy'; cases hy'⟩, fun hc => ?_⟩
    rw [ec] at hc
    obtain ⟨X, hX, hm, -⟩ := hB hc
    refine ⟨X, hgap1 X hX, fun y' hy' => (by rw [hp1] at hy'; cases hy'), fun _ => ?_⟩
    rw [e1]; exact hm y hph0

theorem xi_zero {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (e : ℝ) (c o : Fin k) :
    XA r e c 0 ∧ XB r e c o 0 := by
  have h0 : r.c₀ = PlaneInstance.initialConf axes_fat ((bhagatProg.run k).at inst.pattern) rfl
      inst := hadm.1
  have hp : r.posAt 0 c = inst.start c := by
    show (r.c₀ c).1.1 = inst.start c
    rw [h0]; rfl
  refine ⟨⟨by rw [hp]; simp, fun y h => by simp [Assemble.PlaneEvents.ERun.state] at h⟩,
    fun hc => ?_⟩
  rw [col_zero inst r d hadm c] at hc
  rcases hc with h | h | h <;> exact absurd h (by decide)

/-- **The outward and gap clauses on the S1 prefix**, for both ends. -/
theorem xi_all {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (Y : ℝ)
    (htop : ∀ i, inst.start i 1 ≤ Y) (a b : Fin k) (hab : a ≠ b)
    (hExa : Ext inst Y (-1) a) (hExb : Ext inst Y 1 b) (T : ℕ)
    (hP : ∀ s ≤ T, Inv r s ∧ G inst r Y a b s) (hnr : ∀ s < T, ¬ ReadyS1 r s) :
    ∀ s, s ≤ T → ∀ u ≤ s, (XA r (-1) a u ∧ XB r (-1) a b u) ∧ (XA r 1 b u ∧ XB r 1 b a u) := by
  intro s
  induction s with
  | zero =>
    intro _ u hu
    obtain rfl : u = 0 := Nat.le_zero.1 hu
    exact ⟨xi_zero inst r d hadm _ a b, xi_zero inst r d hadm _ b a⟩
  | succ s ih =>
    intro hs u hu
    have ihs := ih (by omega)
    rcases Nat.lt_or_ge u (s + 1) with h | h
    · exact ihs u (by omega)
    · obtain rfl : u = s + 1 := le_antisymm hu h
      exact ⟨xi_step inst r d hadm Y (-1) 1 (Or.inr rfl) (by norm_num) a b hab hExa hExb htop T
          (fun u hu => (hP u hu).2) (fun u hu => (hP u hu).1) hnr s hs
          (fun u hu => ⟨(ihs u hu).1.1, (ihs u hu).1.2, (ihs u hu).2.1⟩),
        xi_step inst r d hadm Y 1 (-1) (Or.inl rfl) rfl b a hab.symm hExb hExa htop T
          (fun u hu => g_swap (hP u hu).2) (fun u hu => (hP u hu).1) hnr s hs
          (fun u hu => ⟨(ihs u hu).2.1, (ihs u hu).2.2, (ihs u hu).1.1⟩)⟩

/-- **The #3405 gap, case S1** ([Bhagat2024Fat] §3.3): at the first ready time, if the left end
`a` of the topmost start line shows `pivot`, the right end `b` is at least `14` to its right.
Both ends only move outward (vertical moves inclined away from the line, horizontal moves away
from the other end or from the farthest robot of the next line), and the horizontal move of
`a` ends at least `14` outward of a robot it sees on or above the topmost line. -/
theorem s1_gap {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (Y : ℝ) (htop : ∀ i, inst.start i 1 ≤ Y)
    (a b : Fin k) (hab : a ≠ b) (hYa : inst.start a 1 = Y) (hYb : inst.start b 1 = Y)
    (hext : ∀ l, inst.start l 1 = Y →
      inst.start a 0 ≤ inst.start l 0 ∧ inst.start l 0 ≤ inst.start b 0)
    (T : ℕ) (hP : ∀ s ≤ T, Inv r s ∧ G inst r Y a b s) (hnr : ∀ s < T, ¬ ReadyS1 r s)
    (ha : colAt r T a = cPivot) : 14 ≤ r.posAt T b 0 - r.posAt T a 0 := by
  have hExa : Ext inst Y (-1) a := ⟨hYa, fun l hl hla => by
    have h1 := (hext l hl).1
    have hne : inst.start l 0 ≠ inst.start a 0 :=
      fun he => hla (hinj (point_ext he (hl.trans hYa.symm)))
    have := lt_of_le_of_ne h1 (Ne.symm hne)
    linarith⟩
  have hExb : Ext inst Y 1 b := ⟨hYb, fun l hl hlb => by
    have h1 := (hext l hl).2
    have hne : inst.start l 0 ≠ inst.start b 0 :=
      fun he => hlb (hinj (point_ext he (hl.trans hYb.symm)))
    have := lt_of_le_of_ne h1 hne
    linarith⟩
  obtain ⟨⟨-, hB⟩, -⟩ := xi_all inst r d hadm Y htop a b hab hExa hExb T hP hnr T le_rfl T le_rfl
  obtain ⟨X, hX, hm, hn⟩ := hB (Or.inr (Or.inr ha))
  have hpX : r.posAt T a 0 = X := by
    by_cases hmv : ∃ y, (r.state T).phase a = .moving y
    · obtain ⟨y, hy⟩ := hmv
      rw [← piv_pending inst r d hadm T a y ha hy]
      exact hm y hy
    · push Not at hmv
      exact hn hmv
  linarith

/-- **`S1GapObl` holds** for the two ends of the topmost start line. -/
theorem s1GapObl_of {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (Y : ℝ) (htop : ∀ i, inst.start i 1 ≤ Y)
    (a b : Fin k) (hab : a ≠ b) (hYa : inst.start a 1 = Y) (hYb : inst.start b 1 = Y)
    (hext : ∀ l, inst.start l 1 = Y →
      inst.start a 0 ≤ inst.start l 0 ∧ inst.start l 0 ≤ inst.start b 0) :
    S1GapObl inst r Y a b := by
  intro T x y hxy hP hnr hne hx hy _
  have hxm : x = a ∨ x = b := by
    have : x ∈ ({a, b} : Finset (Fin k)) := hxy ▸ (by simp)
    simpa using this
  have hym : y = a ∨ y = b := by
    have : y ∈ ({a, b} : Finset (Fin k)) := hxy ▸ (by simp)
    simpa using this
  rcases hxm with rfl | rfl <;> rcases hym with rfl | rfl
  · exact absurd rfl hne
  · have := s1_gap inst hinj r d hadm Y htop x y hab hYa hYb hext T hP hnr hx
    rw [abs_sub_comm]; exact this.trans (le_abs_self _)
  · have := s1_gap inst hinj r d hadm Y htop y x hab hYa hYb hext T hP hnr hy
    exact this.trans (le_abs_self _)
  · exact absurd rfl hne

/-! ## Case data, the S2 pre-ready clause and the dead state (14 Dec 13:5x ruling) -/

/-! ## `EmoveExp`: rule facts and the step (15 Dec plan, #3808) -/

/-- Only a `vertex` robot outputs `emove`. -/
theorem emove_src (p : P) (col : Col) (O : Finset (P × Col))
    (h : (bRule p col O).1 = cEmove) : col = cVertex := by
  by_contra hc
  fin_cases col <;> simp (config := {decide := true}) only [bRule, ite_true, ite_false] at h hc
  all_goals first
    | exact hc rfl
    | exact absurd h (by decide)
    | (unfold offRule at h; split_ifs at h <;> (try unfold selectRule at h) <;>
        (try unfold interRule at h) <;> (try unfold markCol at h) <;>
        (try split_ifs at h) <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold candRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold hmoveRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold pivotRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold prefreeRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold freeRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold expRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold expandedRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold mvRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))

/-- The only exit from `expFam` is `expanded → pivot`. -/
theorem exp_exit (p : P) (col : Col) (O : Finset (P × Col)) (hc : col ∈ expFam)
    (h : (bRule p col O).1 ∉ expFam) : col = cExpanded := by
  have hc' : col = cExpansion ∨ col = cPemove ∨ col = cExpanded := by
    clear h; revert hc col; decide
  rcases hc' with rfl | rfl | rfl
  · simp (config := {decide := true}) only [bRule, ite_true, ite_false] at h
    try (unfold expRule at h; split_ifs at h <;> dsimp only at h <;> exact absurd (by decide) h)
  · simp (config := {decide := true}) only [bRule, ite_true, ite_false] at h
  · rfl

/-- **Step of `EmoveExp`, robot already `emove`**: a pivot leaving `expFam` was `expanded` at
`t`, and `ExpPart` at `t` (clause 3) forbids `emove` at `t`. -/
theorem emoveExp_step_kept {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k)
    (t₀ t : ℕ) (hexp : ExpPart r a b t₀ t) (hE : EmoveExp r a b t) (l : Fin k)
    (hlt : colAt r t l = cEmove) :
    colAt r (t + 1) a ∈ expFam ∨ colAt r (t + 1) b ∈ expFam := by
  have leave : ∀ x, colAt r t x ∈ expFam → colAt r (t + 1) x ∉ expFam →
      colAt r t x = cExpanded := by
    intro x hx hn
    have ne : colAt r (t + 1) x ≠ colAt r t x := fun e => hn (e ▸ hx)
    obtain ⟨m, -, -, -, hcm, σ, -, out⟩ := EntryLook.entry_look inst r d hadm t x ne
    rw [out, gRule_eq] at hn
    rw [← hcm]
    exact exp_exit (flipX σ (r.posAt m x)) (colAt r m x)
      (flipO σ (gviewF (fun j => (r.posAt m j, colAt r m j)) x)) (by rw [hcm]; exact hx) hn
  by_contra hno
  push Not at hno
  have hpre := hE l hlt
  obtain ⟨cx0, R0, e, -, -, hpq, -, hc3, -, -⟩ := hexp hpre
  have := (hc3 ?_).2 l
  · exact this hlt
  rcases hpre with ha | hb
  · have := (hpq a b e (Or.inl ⟨rfl, rfl, rfl⟩)).2.2.2.2.1 (leave a ha hno.1)
    exact Or.inl this
  · have := (hpq b a (-e) (Or.inr ⟨rfl, rfl, rfl⟩)).2.2.2.2.1 (leave b hb hno.2)
    exact Or.inr (Or.inl this)

/-- **The stale `vertex` *Compute***, the only other way to reach `emove` at `t + 1` (open:
needs `ExpSight`, `exp_pending` and `DodgePart` clause 8; see the 14 Dec note of #3721). -/
def EmoveEntryObl {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (a b : Fin k) (t : ℕ) : Prop :=
  ∀ l, colAt r t l = cVertex → colAt r (t + 1) l = cEmove →
    colAt r (t + 1) a ∈ expFam ∨ colAt r (t + 1) b ∈ expFam

/-- **Step of `EmoveExp`**, modulo the stale `vertex` *Compute*. -/
theorem emoveExp_step {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k)
    (t₀ t : ℕ) (hexp : ExpPart r a b t₀ t) (hE : EmoveExp r a b t)
    (hentry : EmoveEntryObl r a b t) : EmoveExp r a b (t + 1) := by
  intro l hl
  by_cases hlt : colAt r t l = cEmove
  · exact emoveExp_step_kept inst r d hadm a b t₀ t hexp hE l hlt
  · have ne : colAt r (t + 1) l ≠ colAt r t l := fun e => hlt (e ▸ hl)
    obtain ⟨m, -, -, -, hcm, σ, -, out⟩ := EntryLook.entry_look inst r d hadm t l ne
    rw [out, gRule_eq] at hl
    have hv := emove_src _ _ _ hl
    exact hentry l (by rw [← hcm]; exact hv) (by rw [out, gRule_eq]; exact hl)

/-- **Case S1 configuration**: `Y` is the height of the topmost start line, `a` and `b` are its
left and right ends (two distinct robots on it). -/
def S1Config {k : ℕ} (inst : PlaneInstance k) (Y : ℝ) (a b : Fin k) : Prop :=
  (∀ i, inst.start i 1 ≤ Y) ∧ a ≠ b ∧ inst.start a 1 = Y ∧ inst.start b 1 = Y ∧
    ∀ l, inst.start l 1 = Y → inst.start a 0 ≤ inst.start l 0 ∧ inst.start l 0 ≤ inst.start b 0

/-- **The S2 pre-ready clause** ([Bhagat2024Fat] §3.2, case S2: a unique topmost robot `i`; `b`
is the second pivot, chosen by the run): every robot other than `i` and `b` shows `off` or `mid`,
stands at its start point, and any pending move of it targets its start point. -/
def S2Pre {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst) (i b : Fin k)
    (t : ℕ) : Prop :=
  ∀ l, l ≠ i → l ≠ b → (colAt r t l = cOff ∨ colAt r t l = cMid) ∧
    r.posAt t l = inst.start l ∧ ∀ y : P, (r.state t).phase l = .moving y → y = inst.start l

/-- **The dead state `D`** (#3627): a pivot shows `expansion` while every other robot is placed
(`vertex` or `expand moving`). -/
def DeadState {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t : ℕ) : Prop :=
  (colAt r t a = cExpansion ∨ colAt r t b = cExpansion) ∧
    ∀ j, j ≠ a → j ≠ b → colAt r t j ∈ ({cVertex, cEmove} : Finset Col)

/-- **Preservation of `PhaseQ`** by one step, for any pre-ready clause `Pre` with its own step
and first-ready cut. -/
theorem phase_step {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (Pre : ℕ → Prop)
    (a b : Fin k)
    (hpreStep : ∀ t, (∀ s ≤ t, Inv r s ∧ Pre s) → (∀ s ≤ t, ¬ ReadyS1 r s) → Inv r (t + 1) →
      Pre (t + 1))
    (hready : ∀ T, (∀ s ≤ T, Inv r s ∧ Pre s) → (∀ s < T, ¬ ReadyS1 r s) → ReadyS1 r T →
      NoEntryRule r {a, b} (T - 1) →
      ∃ x y, ({x, y} : Finset (Fin k)) = {a, b} ∧ ReadyW r x y T ∧ CutClean r T)
    (hNoEnt : NoEntryObl Pre r a b) (hArr : ArrStepObl r a b)
    (t : ℕ) (hpre : ∀ s ≤ t, Inv r s ∧ PhaseQ Pre r a b s) (hinv : Inv r (t + 1)) :
    PhaseQ Pre r a b (t + 1) := by
  have hz : ∀ l ∉ ({a, b} : Finset (Fin k)), colAt r 0 l ∉ candFam ∪ pivFam := fun l _ => by
    rw [col_zero inst r d hadm l]; decide
  have hent := entrants_step_rule inst r d hadm {a, b} t hz (hNoEnt t hpre)
  have hInv : ∀ s ≤ t + 1, Inv r s := fun s hs => by
    rcases Nat.lt_or_ge s (t + 1) with h | h
    · exact (hpre s (by omega)).1
    · obtain rfl : s = t + 1 := le_antisymm hs h
      exact hinv
  refine ⟨hent, ?_⟩
  rcases (hpre t le_rfl).2.2 with ⟨hP, hnr⟩ | ⟨x, y, t₀, hxy, ht₀, ⟨hfst, hWin⟩, hW⟩
  · have hall : ∀ s ≤ t, Inv r s ∧ Pre s := by
      intro s hs
      refine ⟨(hpre s hs).1, ?_⟩
      rcases (hpre s hs).2.2 with ⟨h, -⟩ | ⟨x, y, t₁, -, h₁, -, hW⟩
      · exact h
      · exact absurd (readyS1_of_readyW r x y t₁ (hW t₁ le_rfl h₁).1) (hnr t₁ (by omega))
    have hP1 := hpreStep t hall hnr hinv
    by_cases hR : ReadyS1 r (t + 1)
    · have hall1 : ∀ s ≤ t + 1, Inv r s ∧ Pre s := fun s hs => by
        rcases Nat.lt_or_ge s (t + 1) with h | h
        · exact hall s (by omega)
        · obtain rfl : s = t + 1 := le_antisymm hs h
          exact ⟨hinv, hP1⟩
      obtain ⟨x, y, hxy, hW, hC⟩ := hready (t + 1) hall1 (fun s hs => hnr s (by omega)) hR
        (by rw [Nat.add_sub_cancel]; exact hNoEnt t hpre)
      refine Or.inr ⟨x, y, t + 1, hxy, le_rfl, ⟨fun s hs => hnr s (by omega),
        fun s h1 h2 => ?_⟩, fun s h1 h2 => ?_⟩
      · obtain rfl : s = t + 1 := le_antisymm h2 h1
        exact win_init r x y (t + 1) hW hC
      · obtain rfl : s = t + 1 := le_antisymm h2 h1
        exact arr_init_w inst r d hadm x y (t + 1) hW
    · refine Or.inl ⟨hP1, fun s hs => ?_⟩
      rcases Nat.lt_or_ge s (t + 1) with h | h
      · exact hnr s (by omega)
      · obtain rfl : s = t + 1 := le_antisymm hs h
        exact hR
  · have hS := hArr x y t₀ t hxy ht₀ hW hWin hInv hent (hNoEnt t hpre)
    refine Or.inr ⟨x, y, t₀, hxy, by omega, ⟨hfst, fun s h1 h2 => ?_⟩, fun s h1 h2 => ?_⟩
    · rcases Nat.lt_or_ge s (t + 1) with h | h
      · exact hWin s h1 (by omega)
      · obtain rfl : s = t + 1 := le_antisymm h2 h
        exact hS.2
    · rcases Nat.lt_or_ge s (t + 1) with h | h
      · exact hW s h1 (by omega)
      · obtain rfl : s = t + 1 := le_antisymm h2 h
        exact ⟨(hW t₀ le_rfl ht₀).1, hS.1⟩

/-- **The certificate** (R0): `Inv` and `PhaseQ` at every time, from the *Look* pieces receiving
the certificate on the prefix, the pre-ready step and cut, and the step obligations (generic in
the pre-ready clause; instantiated by `cert_s1_of` and, in case S2, by the piece `cert_s2_run`). -/
theorem cert_phase {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (hfat : FatConfig inst.start) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (Pre : ℕ → Prop)
    (a b : Fin k) (hpre0 : Pre 0)
    (hpreStep : ∀ t, (∀ s ≤ t, Inv r s ∧ Pre s) → (∀ s ≤ t, ¬ ReadyS1 r s) → Inv r (t + 1) →
      Pre (t + 1))
    (hready : ∀ T, (∀ s ≤ T, Inv r s ∧ Pre s) → (∀ s < T, ¬ ReadyS1 r s) → ReadyS1 r T →
      NoEntryRule r {a, b} (T - 1) →
      ∃ x y, ({x, y} : Finset (Fin k)) = {a, b} ∧ ReadyW r x y T ∧ CutClean r T)
    (hNoEnt : NoEntryObl Pre r a b) (hArr : ArrStepObl r a b)
    (hlook : ∀ t i, (∀ s ≤ t, Inv r s ∧ PhaseQ Pre r a b s) → r.ev t = .look i →
      (r.state t).phase i = .idle → ∀ j, j ≠ i → SepAt r (t + 1) i j) :
    ∀ t, Inv r t ∧ PhaseQ Pre r a b t := by
  refine cert_induction r (PhaseQ Pre r a b) (inv_zero inst hinj hfat r d hadm) ?_ hlook
    (fun t h hi => phase_step inst r d hadm Pre a b hpreStep hready hNoEnt hArr t h hi)
  refine ⟨fun s hs l _ => ?_, Or.inl ⟨hpre0, fun s hs => ?_⟩⟩
  · obtain rfl : s = 0 := Nat.le_zero.1 hs
    rw [col_zero inst r d hadm l]; decide
  · obtain rfl : s = 0 := Nat.le_zero.1 hs
    exact not_ready_zero inst r d hadm

/-- **Case S1, from the pieces**: `PhaseQ` with `Pre := G`, for the left end `a` and the right
end `b` of the topmost start line `Y`. The first-ready cut is `first_s1_readyW` with the gap
`s1GapObl_of`; the remaining hypotheses are the pieces P1 (`hstep`), P2 (`hNoEnt`), P3 (`hArr`)
and P4 (`hlook`), discharged in `PhaseCertificate.cert_s1`. -/
theorem cert_s1_of {k : ℕ} (inst : PlaneInstance k) (hinj : Function.Injective inst.start)
    (hfat : FatConfig inst.start) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (Y : ℝ) (a b : Fin k)
    (hS : S1Config inst Y a b)
    (hstep : ∀ t, (∀ s ≤ t, G inst r Y a b s) → (∀ s ≤ t, ¬ ReadyS1 r s) →
      (∀ s ≤ t, ∀ x y, x ≠ y → 2 ≤ dist (r.posAt s x) (r.posAt s y)) →
      NoEntryRule r {a, b} t → G inst r Y a b (t + 1))
    (hNoEnt : NoEntryObl (G inst r Y a b) r a b) (hArr : ArrStepObl r a b)
    (hlook : ∀ t i, (∀ s ≤ t, Inv r s ∧ PhaseQ (G inst r Y a b) r a b s) → r.ev t = .look i →
      (r.state t).phase i = .idle → ∀ j, j ≠ i → SepAt r (t + 1) i j) :
    ∀ t, Inv r t ∧ PhaseQ (G inst r Y a b) r a b t := by
  obtain ⟨htop, hab, hYa, hYb, hext⟩ := hS
  have hgap := s1GapObl_of inst hinj r d hadm Y htop a b hab hYa hYb hext
  refine cert_phase inst hinj hfat r d hadm (G inst r Y a b) a b (g_zero inst r d hadm Y a b)
    (fun t h hnr _ => hstep t (fun s hs => (h s hs).2) hnr
      (fun s hs => sep_of_inv r s (h s hs).1)
      (hNoEnt t (fun s hs => ⟨(h s hs).1, entrants_of_g (fun u hu => (h u (hu.trans hs)).2),
        Or.inl ⟨(h s hs).2, fun u hu => hnr u (hu.trans hs)⟩⟩))) ?_ hNoEnt hArr hlook
  intro T hP hfirst hR hne
  obtain ⟨x, y, hxy, hx, hy, hyy, hr⟩ := hR
  have hGT := (hP T le_rfl).2
  have mem : ∀ z, colAt r T z = cPivot → z = a ∨ z = b := by
    intro z hz
    by_contra hn
    push Not at hn
    exact g_ent hGT z (by simp [hn.1, hn.2]) (by rw [hz]; decide)
  have hg : ∀ m < T, G inst r Y a b m := fun m hm => (hP m hm.le).2
  rcases mem x hx with h1 | h1 <;> rcases mem y hy with h2 | h2
  · exact absurd (h1.trans h2.symm) hxy
  · have e : ({x, y} : Finset (Fin k)) = {a, b} := by rw [h1, h2]
    refine ⟨x, y, e, first_s1_readyW inst r d hadm x y T hxy hx hy hyy hr
      (hgap T x y e hP hfirst hxy hx hy hyy) Y htop (fun m hm => ?_) hfirst
      (by rw [e]; exact hne)⟩
    rw [h1, h2]; exact hg m hm
  · have e : ({x, y} : Finset (Fin k)) = {a, b} := by rw [h1, h2, Finset.pair_comm]
    refine ⟨x, y, e, first_s1_readyW inst r d hadm x y T hxy hx hy hyy hr
      (hgap T x y e hP hfirst hxy hx hy hyy) Y htop (fun m hm => ?_) hfirst
      (by rw [e]; exact hne)⟩
    rw [h1, h2]; exact g_swap (hg m hm)
  · exact absurd (h1.trans h2.symm) hxy

/-- **R1 witness**: the certificate carries an entrant pair in every phase. -/
theorem phaseQ_entrants {Pre : ℕ → Prop} {k : ℕ} {inst : PlaneInstance k}
    {r : Stmts.Run bhagatProg k inst} {a b : Fin k} {t : ℕ} (h : PhaseQ Pre r a b t) :
    ∃ a b : Fin k, Entrants r {a, b} t :=
  ⟨a, b, h.1⟩

/-- **R4 premises**: after the first ready time the certificate gives the first ready time
`t₀ ≤ t` and `ArrInvW` on `[t₀, t]`, for the identity pair `{a, b}`. -/
theorem phaseQ_post {Pre : ℕ → Prop} {k : ℕ} {inst : PlaneInstance k}
    {r : Stmts.Run bhagatProg k inst} {a b : Fin k} {t : ℕ} (h : PhaseQ Pre r a b t)
    (hR : ∃ s ≤ t, ReadyS1 r s) : PostQ r a b t := by
  rcases h.2 with ⟨-, hn⟩ | hp
  · obtain ⟨s, hs, hr⟩ := hR
    exact absurd hr (hn s hs)
  · exact hp

/-- **R0, run-indexed** (replaces `LookSafeQ`, 14 Dec ruling): a *Look* of a robot of a colour in
`C` is safe on every admitted run of case S1, given `Inv` and the S1 certificate
`PhaseQ (G inst r Y a b) r a b` on the prefix, for the run's own topmost line `Y` and ends `a`,
`b`.  The type of the S1 *Look* pieces that need the certificate (`SafetyCandVertLow*`,
`SafetyOffDodge*`). -/
def LookSafeS1 (C : Col → Prop) : Prop :=
  ∀ (k : ℕ) (inst : PlaneInstance k), 3 ≤ k → Function.Injective inst.start →
    FatConfig inst.start →
    ∀ (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r), RunAdmitted bhagatProg inst r d →
      ∀ (Y : ℝ) (a b : Fin k), S1Config inst Y a b →
      ∀ t i, (∀ s ≤ t, Inv r s ∧ PhaseQ (G inst r Y a b) r a b s) → r.ev t = .look i →
        (r.state t).phase i = .idle → C (colAt r t i) → ∀ j, j ≠ i → SepAt r (t + 1) i j

/-- A *Look* piece needing only `Inv` on the prefix is `LookSafeS1`. -/
theorem lookSafeS1_of_lookSafe (C : Col → Prop) (H : LookSafe C) : LookSafeS1 C := by
  intro k inst hk hinj hfat r d hadm Y a b _ t i h he hi hc j hj
  exact H k inst hk hinj hfat r d hadm t i (fun s hs => (h s hs).1) he hi hc j hj

end

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate