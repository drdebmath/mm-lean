module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertArrPiv
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertArrRest
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertArrDodge
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertArrExp
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertArrLook
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertArrStepExpND
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertArrStepWinVert
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertArrStepWinSight
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertArrStepWinDodge
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertArrStepWinOff
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertLookS1Align1
public import MobilityMatters.Survey.MutualVisibility.Shared.FlDy
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertArrStep (piece of #3721)

[Bhagat2024Fat] §3.3–3.5, Lemma 3.1 and the clauses of `ArrangedInv.ArrInv`.  **To prove**
`arr_step : ArrStepObl r a b` for every admitted run from a legal start: for pivots
`{x, y} = {a, b}` weakly ready at `t₀ ≤ t` (`ArrInvW r x y t₀ s` for every `s ∈ [t₀, t]`, i.e.
`ReadyW` at `t₀` and `ArrInv` on the window), `Inv` up to `t + 1` and the entrant clause
`Entrants r {a, b} (t + 1)` (no robot outside `{a, b}` shows a colour of `candFam ∪ pivFam` up
to `t + 1`), `ArrInv r x y t₀ (t + 1)` holds.  Cases of the step: stale *Look*s (a held snapshot
from before `t₀` is of the ready form or its *Compute* is quiet: `ReadyW` clause (a), with
`pivot_quiet`, `select_quiet`), *Compute*, *progress*, *arrive*.  This is the conjunction of the
five pieces `ArrangedStep{Piv,Rest,Dodge,Exp,Look}.step_*_bounded` (#3621–#3626) after the
approved migration `ReadyAt → ReadyW` (13 Dec 06:2x ruling); `step_piv` (#3621) and `step_snap`
(#3625) are proved there and may be adapted; `arr_init_w`, `snap_since`, `pivot_target` are in
the core.  The entrant clause replaces the pivot-uniqueness premise (finding of #3622: an
`off`/`mid` *Compute* without a two-pivot view goes through `selectRule`).  Split further if needed
(one piece per `ArrInv` clause).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.3–3.5, Lemma 3.1, `ArrInv` half | `arr_inv_step` | PROVED here from the pieces `PhaseCertArr{Piv,Rest,Dodge,Exp}.arr_*` (#3807–#3810) and `PhaseCertArrLook.arr_look` (#3811); `SnapPart` is `snap_since`, `t₀ ≤ t + 1` is direct |
| window clauses `Win` (15 Dec restub, #3721 ruling) | `win_step` | PROVED here by `win_succ_of` from the leaves #3996–#3999 (`win_vert`, `win_sight`, `win_dodge`, `win_off`) and the caller obligations `fresh_look_clear`, `stale_clear`, `band_sight`; was: preservation of `EmoveExp`, `ExpSight`, `Spacing`, `DodgeExcl`, `OffClear`, `AlignHist`, `ExpNoAlign`, `VertexLow`, `OffStill` (`offStill_step`), `Landed`, `HeldNoEntry` (`heldNoEntry_step`), `ExpNoDodge` (given), `DodgeHeld`, `VertexHigh` (core, `Win`); `emoveExp_step` reduces `EmoveExp` to `EmoveEntryObl`; `exp_pending` is `ExpStill`. Split further (one piece per clause) |
| step premises of `win_dodge`/`win_off` (16 Dec 01:30 ruling on #3999, 03:1x ruling on #3998) | `fresh_look_clear`, `stale_clear`, `band_sight` | PROVED here (band sight: plane geometry `PhaseCertArrStepWinDodge.bs_sees`; positions from the run `bs_disc`, `bs_out`, `bs_class`); W3998/W3999b show they do not follow from the clauses alone |
| `StaleClear` (22 Dec) | `stale_al` (`lp_clear`: all executed selections in play are at one level, line-mates on opposite sides), `stale_dg` (`lp_dw`, `lp_dq`, `lp_dd`; run invariants `lp_landLow`, `lp_al2`, `lp_out3`, `mv2_rec` derived from the window, no new `Win` clause) | PROVED |
| `FreshLookClear` reduction (20 Dec, W3721J follow-up) | `flc_reduce`, `fl_quiet`, `fl_high`, `fl_vac`, `fl_mv23` (H3: `move2`/`move3` *Look* vs `DodgePath`) | PROVED; `fresh_look_clear` = `flc_reduce` + the cases `flc_off` (C1, PROVED: `lp_opp`, `lp_mv`, `lp_land`, `lp_lean`, `c1_up_mv`, `c1_fld`), `flc_al` (C2, PROVED), `flc_mv1` (C3, PROVED) |
| C3, dodger part (20 Dec): a `move1` *Look* vs every other idle `move1` `DodgePath` | `fl_mv1_path`, `fl_mv1_fld`; plane geometry `SegSeg.seg_pair_clear` (two disjoint segments clear at their ends are clear) | PROVED; `flc_mv1` = `flc_mv1_al` (aligner paths vs the new `move1` path, PROVED 21 Dec: history `mh_hist`, heights or sides, `seg_pair_clear`) + `fl_mv1_fld` |
| C2, `align1`/`align1o` *Look* (20 Dec, W3721I/J) | `c2_al1_res`, `c2_height`, `c2_levels`, `c2_split` (different selection levels: paths `3` apart), `eq_hno`, and the line lemmas `ln_two` (two selectors on one line), `ln_room`, `ln_dodge_lt`, `ln_dodge` (no dodge from the line of a selector), from `PrefreeWindow` (22 Dec) | PROVED; `flc_al` = `fl_quiet` + `c2_split` + `flc_al_eq` (equal level, PROVED 21 Dec: `eq_rec`, `eq_persist`, `eq_path`, `eq_hold`, `eq_early`, `eq_pair`, `eq_side_R`, `eq_sep2`) and `flc_al_fld` (vs `move1` paths: PROVED 21 Dec from `fl_al_tgt` + `flc_al_fld_of` (heights or sides, `seg_pair_clear`), and the history obligation `flc_al_fld_hist` (`FldHist`, PROVED 21 Dec: `mv_rec`, `hs_left`, `ln_dodge`, `hs_seg`, `hs_last`, `hs_stay`)) |
| successor `ExpNoDodge` (third extension, 15 Dec 09:44 ruling) | `exp_step` | PROVED here as `PhaseCertArrStepExpND.exp_nd` (leaf #3995): `ExpNoDodgeStepObl`, from the windows on `[t₀, t]` only (no `ArrInv` at `t + 1`): a pivot locks only at a view without free space and without moving robots, so no `dodgeFam` robot and no held `align1`/`move1` snapshot survives into an expansion (uses `DodgeExcl`, `DodgeHeld`, `AlignHist`, `Landed`, `sees_up`) |
| the arranged step | `arr_step` | `arrStepObl_of exp_step arr_inv_step win_step` |

Restub of 15 Dec (#3721): `ArrStepObl` now also gives the window clauses `Win` on `[t₀, t]` and owes
`Win` at `t + 1`; the clause pieces #3807–#3811 keep their statements (the `Win` window is
available to them once they are restubbed by this task's holder).  Third extension (15 Dec 09:44
ruling): `ArrStepObl` also gives `NoEntryRule` up to `t`; the successor `ExpNoDodge` is the
separate obligation `exp_step`, passed to `arr_inv_step` (for `DodgePart`) and to `win_step`.
Fifth extension (16 Dec 01:1x ruling): `Win` also carries `FreeSide` (owed by
`win_dodge`, #3998), `ExpNoFree` (22 Dec: `PrefreeWindow.window_all`), `AlignPathMv` (owed by `win_off`, #3999) and `CutQuiet` of the cut (carried);
`ExpSight` is in decision form ((A) decision, (B) finished-arc sight; owed by `win_sight`, #3997).
22 Dec: `win_succ_of` takes the clauses of the current `Win`: `LandBox`, `SelHist` added, `FreeSideMv4` (refuted by W3998G,
dropped from the core) removed.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrStep

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate


/-- **P3, `ArrInv` half**: the five clause pieces. -/
theorem arr_inv_step (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) :
    ArrInvStepObl r a b := by
  intro x y t₀ t hxy ht hH hWin hinv hent hX
  have hent' : Entrants r {x, y} (t + 1) := by rw [hxy]; exact hent
  have hpiv := PhaseCertArrPiv.arr_piv k inst hk hinj hfat r d hadm x y t₀ t ht hH hinv hent'
  have hrest := PhaseCertArrRest.arr_rest k inst hk hinj hfat r d hadm x y t₀ t ht hH hWin hinv hent'
    hpiv
  have hdodge := PhaseCertArrDodge.arr_dodge k inst hk hinj hfat r d hadm x y t₀ t ht hH hWin hinv
    hent' hpiv hrest hX
  have hexp := PhaseCertArrExp.arr_exp k inst hk hinj hfat r d hadm x y t₀ t ht hH hWin hinv hent'
    hpiv hrest hdodge
  have hlook := PhaseCertArrLook.arr_look k inst hk hinj hfat r d hadm x y t₀ t ht hH hWin hinv
    hent' hpiv hrest hdodge hexp
  exact ⟨Nat.le_succ_of_le ht, hpiv, hrest, hdodge, hexp,
    snap_since r t₀ (t + 1) (Nat.le_succ_of_le ht), hlook⟩

/-- `ExpNoAlign` is the `align` half of `ExpNoDodge` (`dodgeFam ⊇ {align1, align2}`). -/
theorem expNoAlign_of_expNoDodge {k : ℕ} {inst : PlaneInstance k}
    {r : Stmts.Run bhagatProg k inst} {a b : Fin k} {t : ℕ} (h : ExpNoDodge r a b t) :
    ExpNoAlign r a b t := by
  intro hE l
  obtain ⟨h1, h2⟩ := h hE l
  refine ⟨fun hm => h1 ?_, fun a' cf hph hc σ hσ heq => h2 a' cf hph hc σ hσ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hm | hm | hm <;> simp [dodgeFam, hm]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at heq ⊢
    rcases heq with h | h <;> simp [h]

/-- **Reduction of `win_step`**: `EmoveExp` (by `emoveExp_step`, modulo `EmoveEntryObl`),
`ExpNoAlign` (from `ExpNoDodge`), `OffStill` (`offStill_step`), `HeldNoEntry`
(`heldNoEntry_step`) and `ExpNoDodge` (given) are discharged here; the other clauses at `t + 1`
remain as premises; `CutQuiet` of the cut (fifth extension) is carried from `Win` at `t`. -/
theorem win_succ_of {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) {a b x y : Fin k}
    {t₀ t : ℕ} (hxy : ({x, y} : Finset (Fin k)) = {a, b}) (ht : t₀ ≤ t)
    (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hno : NoEntryRule r {a, b} t)
    (hX : ExpNoDodge r x y (t + 1)) (hA : ArrInv r x y t₀ (t + 1))
    (hEE : EmoveEntryObl r x y t) (hS : ExpSight r x y (t + 1)) (hSp : Spacing r (t + 1))
    (hDE : DodgeExcl r x y t₀ (t + 1)) (hOC : OffClear r x y t₀ (t + 1))
    (hAH : AlignHist r t₀ (t + 1)) (hVL : VertexLow r x y t₀ (t + 1))
    (hLd : Landed r x y t₀ (t + 1)) (hDH : DodgeHeld r x y t₀ (t + 1))
    (hFS : FreeSide r x y t₀ (t + 1)) (hENF : ExpNoFree r x y (t + 1))
    (hAPM : AlignPathMv r x y (t + 1))
    (hAP : AlignPath r x y (t + 1)) (hMS : MvSide r x y (t + 1))
    (hDP : DodgePath r x y t₀ (t + 1)) (hVR : VertexRows r x y (t + 1))
    (hVH : VertexHigh r x y t₀ (t + 1)) (hLB : LandBox r x y t₀ (t + 1))
    (hSH : SelHist r t₀ (t + 1)) : Win r x y t₀ (t + 1) := by
  have hWt := hWin t ht le_rfl
  have hexp : ExpPart r x y t₀ t := (hH t ht le_rfl).2.2.2.2.2.1
  exact ⟨emoveExp_step inst r d hadm x y t₀ t hexp hWt.1 hEE, hS, hSp, hDE, hOC, hAH,
    expNoAlign_of_expNoDodge hX, hVL, offStill_step inst r d hadm t₀ t ht hWt.2.2.2.2.2.2.2.2.1,
    hLd, heldNoEntry_step hxy hA hno, hX,
    ⟨⟨hDH, hFS, hENF, hAPM, ⟨win_cutQuiet hWt, hLB, hSH⟩⟩, hAP, hMS, hDP, hVR⟩, hVH⟩

/-- **P3, successor `ExpNoDodge`** (leaf #3995): from the windows on `[t₀, t]`, before `DodgePart`. -/
theorem exp_step (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) :
    ExpNoDodgeStepObl r a b :=
  PhaseCertArrStepExpND.exp_nd k inst hk hinj hfat r d hadm a b

/-! ## `FreshLookClear`: reduction to the selecting and dodging *Look*s (20 Dec, lane 1)

`flc_reduce` settles every idle *Look* whose new reservation is the robot's point (`fl_quiet`),
lies at height `≥ L_p - 2` (`fl_high`: pivots, `vertex → emove`, `move2`, `move3`), or happens
during an expansion (`fl_vac`), and the dodge-path part for `move2`/`move3` (`fl_mv23`, H3). What
remains are `flc_off` (C1), `flc_al` (C2) and `flc_mv1` (C3). -/

/-- The aligner part (conjuncts 1, 2) of `FreshLookClear` for the looker `l`. -/
def FLA {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t : ℕ) (l : Fin k) : Prop :=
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
        ∀ q ∈ res r (t + 1) l, 2 ≤ dist z q ∧ ((z = y ∧ q = r.posAt (t + 1) l) ∨ 2 < dist z q))

/-- The dodger part (conjunct 3) of `FreshLookClear` for the looker `l`. -/
def FLD {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ t : ℕ) (l : Fin k) : Prop :=
  ∀ j, j ≠ l → colAt r (t + 1) j = cMv1 → (r.state (t + 1)).phase j = .idle →
      ∀ e : ℝ, (e = 1 ∨ e = -1) → 0 < e * (r.posAt (t + 1) j 0 - cxAt r a b (t + 1)) →
      ∀ z ∈ segment ℝ (r.posAt (t + 1) j) !₂[cxAt r a b (t + 1) + 3 * e, lpY r a t₀ + 1],
        ∀ q ∈ res r (t + 1) l, 2 ≤ dist z q ∧
          ((z = r.posAt (t + 1) j ∧ q = r.posAt (t + 1) l) ∨ 2 < dist z q)

/-- Reassembles `FreshLookClear r a b t₀ t` from its two parts. The hypothesis `h` gives, for every looker `l` whose event at `t` is a *Look* and whose phase is `.idle`, both `FLA r a b t l` (the aligner part) and `FLD r a b t₀ t l` (the dodger part); the conclusion splits `FLA` into its two conjuncts and appends `FLD`. -/
theorem flc_of {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ t : ℕ) (h : ∀ l, r.ev t = .look l → (r.state t).phase l = .idle →
      FLA r a b t l ∧ FLD r a b t₀ t l) : FreshLookClear r a b t₀ t := fun l he hi =>
  ⟨(h l he hi).1.1, (h l he hi).1.2, (h l he hi).2⟩

/-- A *Look* moves nobody and changes no colour. -/
theorem fl_look {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (l : Fin k) (hev : r.ev t = .look l) (m : Fin k) :
    r.posAt (t + 1) m = r.posAt t m ∧ colAt r (t + 1) m = colAt r t m := by
  rcases si_cases (r.state t) (r.adv t) (r.ev t) m (r.state (t + 1)) rfl with
    ⟨h, -⟩ | ⟨-, -, h, -⟩ | ⟨he, -⟩ | ⟨y, q, he, -⟩ | ⟨y, he, -⟩
  · exact ⟨by show ((r.state (t + 1)).conf m).1.1 = ((r.state t).conf m).1.1; rw [h], by
      show ((r.state (t + 1)).conf m).1.2 = ((r.state t).conf m).1.2; rw [h]⟩
  · exact ⟨by show ((r.state (t + 1)).conf m).1.1 = ((r.state t).conf m).1.1; rw [h], by
      show ((r.state (t + 1)).conf m).1.2 = ((r.state t).conf m).1.2; rw [h]⟩
  · rw [hev] at he; cases he
  · rw [hev] at he; cases he
  · rw [hev] at he; cases he

/-- A *Look* by `l` at `t` moves no robot, so the positions of both pivots `x` and `y` are unchanged from `t` to `t + 1`; hence the centre `cxAt r x y`, their mean `x`-coordinate, is the same at `t + 1` as at `t`. -/
theorem fl_cx {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (l : Fin k) (hev : r.ev t = .look l) (x y : Fin k) :
    cxAt r x y (t + 1) = cxAt r x y t := by
  unfold cxAt; rw [(fl_look r t l hev x).1, (fl_look r t l hev y).1]

/-- The new target of the looker: its point, or the rule output in some frame. -/
theorem fl_tgt {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (l : Fin k)
    (hev : r.ev t = .look l) (hidle : (r.state t).phase l = .idle) :
    tgt r (t + 1) l = r.posAt (t + 1) l ∨ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      tgt r (t + 1) l = (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).2 := by
  have hP := (fl_look r t l hev l).1
  have hC := (fl_look r t l hev l).2
  rcases si_cases (r.state t) (r.adv t) (r.ev t) l (r.state (t + 1)) rfl with
    ⟨-, hp⟩ | ⟨-, -, -, hp⟩ | ⟨he, -⟩ | ⟨y, q, he, -⟩ | ⟨y, he, -⟩
  · left; unfold tgt; rw [hp, hidle]
  · right
    obtain ⟨h1, h2, σ, hσ, htg⟩ := tgt_looked inst r d hadm (t + 1) l (r.adv t) _ hp
    refine ⟨σ, hσ, ?_⟩
    rw [htg, h1, h2, hP, hC, PhaseCertArrExp.gview_seen]
  · rw [hev] at he; cases he
  · rw [hev] at he; cases he
  · rw [hev] at he; cases he

/-- A rule keeping the robot in local coordinates keeps it in global ones. -/
theorem fl_gfix {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (c : Col) (O : Finset (P × Col))
    (h : (bRule (flipX σ p) c (flipO σ O)).2 = flipX σ p) : (gRule σ p c O).2 = p := by
  rw [PhaseCertArrExp.g_snd, h, Bridge.fb_flip_flip hσ]

/-- **Quiet *Look***: the new target of `l` is its own point. -/
theorem fl_quiet {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ)
    (hW : Win r x y t₀ t) (l : Fin k) (hev : r.ev t = .look l)
    (hidle : (r.state t).phase l = .idle) (htg : tgt r (t + 1) l = r.posAt (t + 1) l) :
    FLA r x y t l ∧ FLD r x y t₀ t l := by
  have hP := fun m => (fl_look r t l hev m).1
  have hC := fun m => (fl_look r t l hev m).2
  have hcx := fl_cx r t l hev x y
  have hres : ∀ q ∈ res r (t + 1) l, q ∈ res r t l := by
    intro q hq
    have h1 : res r (t + 1) l = {r.posAt t l} := by
      unfold res; rw [htg, hP l, segment_same]
    rw [h1] at hq
    have h2 : q = r.posAt t l := hq
    have : tgt r t l = r.posAt t l := by unfold tgt; rw [hidle]
    unfold res; rw [this, segment_same, h2]; rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨⟨-, -, -, hAPM, -⟩, hAP, -, hDP, -⟩, -⟩ := hW
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i hil hc hid p hp hs z hz q hq
    rw [hP i, hC i, hcx, hP p] at hs
    rw [hC i] at hc
    rw [hcx, hP p, hP i] at hz
    rw [PhaseCertArrExp.unch_of inst r d hadm t (Or.inl hev) i hil |>.2.2.1] at hid
    rw [hP i, hP l]
    exact hAP i hc hid p hp hs l (Ne.symm hil) z hz q (hres q hq)
  · intro i w hil hc hid p hp hs z hz q hq
    rw [hC i, hcx, hP p] at hs
    rw [hC i] at hc
    rw [hcx, hP p] at hz
    rw [PhaseCertArrExp.unch_of inst r d hadm t (Or.inl hev) i hil |>.2.2.1] at hid
    rw [hP l]
    exact hAPM i w hc hid p hp hs l (Ne.symm hil) z hz q (hres q hq)
  · intro j hjl hc hid e he hs z hz q hq
    rw [hC j] at hc
    rw [hcx, hP j] at hs
    rw [hcx, hP j] at hz
    rw [PhaseCertArrExp.unch_of inst r d hadm t (Or.inl hev) j hjl |>.2.2.1] at hid
    rw [hP j, hP l]
    exact hDP j hc hid e he hs l (Ne.symm hjl) z hz q (hres q hq)

/-- The vertical coordinate difference of two points is bounded by their Euclidean distance: `|a 1 - b 1| ≤ dist a b` for `a b : P`. -/
theorem fl_dy (a b : P) : |a 1 - b 1| ≤ dist a b := by
  exact MobilityMatters.Survey.MutualVisibility.Shared.FlDy.fl_dy a b

/-- **High reservation**: a new reservation of `l` at height at least `L_p - 2` is clear of every
aligner path (aligners and their targets are more than `5` below `L_p`, `DodgePart` (2)). -/
theorem fl_high {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (x y : Fin k) (t₀ t : ℕ) (hA : ArrInv r x y t₀ (t + 1)) (l : Fin k)
    (hhi : ∀ q ∈ res r (t + 1) l, lpY r x t₀ - 2 ≤ q 1) : FLA r x y t l := by
  obtain ⟨-, -, -, hD, -⟩ := hA
  obtain ⟨-, hD2, -⟩ := hD
  have key : ∀ (u : P), u 1 + 5 < lpY r x t₀ → ∀ X : ℝ, ∀ z ∈ segment ℝ u !₂[X, u 1],
      ∀ q ∈ res r (t + 1) l, 2 < dist z q := by
    intro u hu _X z hz q hq
    have hz1 : z 1 < lpY r x t₀ - 5 :=
      PhaseCertArrRest.ar_seg_lt (by linarith) (by simp; linarith) hz
    have h := fl_dy q z
    have hq1 := hhi q hq
    rw [dist_comm]; rw [abs_of_pos (by linarith)] at h; linarith
  refine ⟨fun i _ hc _ p _ _ z hz q hq => ?_, fun i w _ hc hm p _ _ z hz q hq => ?_⟩
  · have h := key _ (hD2 i (by rcases hc with h | h <;> simp [h])).1 _ z hz q hq
    exact ⟨h.le, Or.inr h⟩
  · have h := key _ ((hD2 i (by rcases hc with h | h <;> simp [h])).2 w hm) _ z hz q hq
    exact ⟨h.le, Or.inr h⟩

/-- During an expansion no robot is `move1` (`ExpNoDodge`): conjunct 3 is vacuous. -/
theorem fl_vac {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (x y : Fin k) (t₀ t : ℕ) (hX : ExpNoDodge r x y (t + 1))
    (hE : colAt r (t + 1) x ∈ expFam ∨ colAt r (t + 1) y ∈ expFam) (l : Fin k) :
    FLD r x y t₀ t l := by
  intro j _ hc
  exact absurd (by rw [hc]; decide) (hX hE j).1

/-- Exhaustive list of the colours outside `candFam`: any `c : Col` with `c ∉ candFam` is one of `cOff`, `cMid`, `cAlign1`, `cAlign1o`, `cAlign2`, `cMv1`, `cMv2`, `cMv3`, `cMv4`, `cVertex`, `cEmove`, `cPivot`, `cPrefree`, `cFree`, `cExpansion`, `cPemove` or `cExpanded`. -/
theorem fl_cols : ∀ c : Col, c ∉ candFam → c = cOff ∨ c = cMid ∨ c = cAlign1 ∨ c = cAlign1o ∨
    c = cAlign2 ∨ c = cMv1 ∨ c = cMv2 ∨ c = cMv3 ∨ c = cMv4 ∨ c = cVertex ∨ c = cEmove ∨
    c = cPivot ∨ (c = cPrefree ∨ c = cFree) ∨ c = cExpansion ∨ c = cPemove ∨ c = cExpanded := by
  decide

/-- Heights of a reservation from its two ends. -/
theorem fl_res_hi {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (s : ℕ)
    (l : Fin k) (L : ℝ) (h1 : L ≤ r.posAt s l 1) (h2 : L ≤ tgt r s l 1) :
    ∀ q ∈ res r s l, L ≤ q 1 := fun _ hq => PhaseCertArrDodge.dg_seg_ge h1 h2 hq

/-- The looker is not moving after its *Look*. -/
theorem fl_nm {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (_hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (l : Fin k)
    (hev : r.ev t = .look l) (hidle : (r.state t).phase l = .idle) :
    ∀ z : P, (r.state (t + 1)).phase l ≠ .moving z := by
  intro z hz
  rcases si_cases (r.state t) (r.adv t) (r.ev t) l (r.state (t + 1)) rfl with
    ⟨-, h1⟩ | ⟨-, -, -, h1⟩ | ⟨he, -⟩ | ⟨y, q, he, -⟩ | ⟨y, he, -⟩
  · rw [h1, hidle] at hz; cases hz
  · rw [h1] at hz; cases hz
  · rw [hev] at he; cases he
  · rw [hev] at he; cases he
  · rw [hev] at he; cases he

/-- **The reduction**: `FreshLookClear` from the four hard cases: an `off`/`mid` robot selecting
(`align1`, `move1`, `align1o`), an `align1`/`align1o` robot, a `move1` robot, and the dodge path
part for a `move2`/`move3` robot. Every other *Look* is quiet, high, or happens during an
expansion. -/
theorem flc_reduce {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k)
    (x y : Fin k) (t₀ t : ℕ) (hxy : ({x, y} : Finset (Fin k)) = {a, b}) (ht : t₀ ≤ t)
    (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s)
    (hent : Entrants r {a, b} (t + 1)) (hno : NoEntryRule r {a, b} t)
    (hX : ExpNoDodge r x y (t + 1)) (hA : ArrInv r x y t₀ (t + 1))
    (hOff : ∀ l, r.ev t = .look l → (r.state t).phase l = .idle →
      (colAt r t l = cOff ∨ colAt r t l = cMid) → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      tgt r (t + 1) l = (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).2 →
      (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).1 ∈
        ({cAlign1, cMv1, cAlign1o} : Finset Col) → FLA r x y t l ∧ FLD r x y t₀ t l)
    (hAl : ∀ l, r.ev t = .look l → (r.state t).phase l = .idle →
      (colAt r t l = cAlign1 ∨ colAt r t l = cAlign1o) → FLA r x y t l ∧ FLD r x y t₀ t l)
    (hMv1 : ∀ l, r.ev t = .look l → (r.state t).phase l = .idle →
      colAt r t l = cMv1 → FLA r x y t l ∧ FLD r x y t₀ t l)
    (hMv23 : ∀ l, r.ev t = .look l → (r.state t).phase l = .idle →
      (colAt r t l = cMv2 ∨ colAt r t l = cMv3) → FLD r x y t₀ t l) :
    FreshLookClear r x y t₀ t := by
  apply flc_of
  intro l hev hidle
  have hWt := hWin t ht le_rfl
  have hP := fun m => (fl_look r t l hev m).1
  have hC := fun m => (fl_look r t l hev m).2
  have hent' : Entrants r {x, y} (t + 1) := by rw [hxy]; exact hent
  have W := PhaseCertArrStepWinOff.wo_W hadm hH hWin hent' hX hA
  have hA0 := hA
  obtain ⟨-, hPv, hRs, hDg, -⟩ := hA
  have hPv' := hPv
  obtain ⟨hcx', hcy', hx1, hy1, -, -, htx, hty⟩ := hPv'
  -- membership in the pivot pair
  have hmem : ∀ m, m ∈ ({a, b} : Finset (Fin k)) → m = x ∨ m = y := by
    intro m hm; rw [← hxy] at hm; simpa using hm
  have hmem' : ∀ m, (m = x ∨ m = y) → m ∈ ({a, b} : Finset (Fin k)) := by
    intro m hm; rw [← hxy]; rcases hm with rfl | rfl <;> simp
  have quiet := fl_quiet inst r d hadm x y t₀ t hWt l hev hidle
  rcases fl_tgt inst r d hadm t l hev hidle with htq | ⟨σ, hσ, htg⟩
  · exact quiet htq
  have qg : (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).2 = r.posAt t l →
      FLA r x y t l ∧ FLD r x y t₀ t l := fun h => quiet (by rw [htg, h, hP l])
  -- pivot robots: the reservation is on `L_p`
  have hpivhi : (l = x ∨ l = y) → ∀ q ∈ res r (t + 1) l, lpY r x t₀ - 2 ≤ q 1 := by
    rintro (rfl | rfl)
    · exact fl_res_hi r (t + 1) l _ (by rw [hx1]; linarith) (by rw [htx]; linarith)
    · exact fl_res_hi r (t + 1) l _ (by rw [hy1]; linarith) (by rw [hty]; linarith)
  have hnc : colAt r t l ∉ candFam := by
    by_cases hl : l ∈ ({a, b} : Finset (Fin k))
    · rcases hmem l hl with rfl | rfl
      · rw [← hC]; intro h; revert hcx'; revert h; generalize colAt r (t + 1) l = c; revert c
        decide
      · rw [← hC]; intro h; revert hcy'; revert h; generalize colAt r (t + 1) l = c; revert c
        decide
    · intro h; exact hent t (Nat.le_succ t) l hl (Finset.mem_union_left _ h)
  have pivl : colAt r t l ∈ pivFam → l = x ∨ l = y := by
    intro h
    by_contra hn
    exact hent t (Nat.le_succ t) l (fun hl => hn (hmem l hl)) (Finset.mem_union_right _ h)
  rcases fl_cols _ hnc with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc |
    hc | hc
  · -- off
    have hla : l ∉ ({a, b} : Finset (Fin k)) := by
      intro hl; rcases hmem l hl with rfl | rfl
      · have := hcx'; rw [hC, hc] at this; exact absurd this (by decide)
      · have := hcy'; rw [hC, hc] at this; exact absurd this (by decide)
    have hout := PrefreeGeo.al_off_out (flipX σ (r.posAt t l)) (colAt r t l)
      (flipO σ (viewAt r t l)) (Or.inl hc)
    rw [← PhaseCertArrExp.g_fst] at hout
    have hne := hno t le_rfl l hla hev hidle (by rw [hc]; decide) σ hσ
    by_cases hom : (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).1 = cOff ∨
        (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).1 = cMid
    · exact qg (offmid_grule_tgt hσ _ _ _ hom)
    · refine hOff l hev hidle (Or.inl hc) σ hσ htg ?_
      revert hout hne hom
      generalize (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).1 = c; revert c; decide
  · -- mid
    have hla : l ∉ ({a, b} : Finset (Fin k)) := by
      intro hl; rcases hmem l hl with rfl | rfl
      · have := hcx'; rw [hC, hc] at this; exact absurd this (by decide)
      · have := hcy'; rw [hC, hc] at this; exact absurd this (by decide)
    have hout := PrefreeGeo.al_off_out (flipX σ (r.posAt t l)) (colAt r t l)
      (flipO σ (viewAt r t l)) (Or.inr hc)
    rw [← PhaseCertArrExp.g_fst] at hout
    have hne := hno t le_rfl l hla hev hidle (by rw [hc]; decide) σ hσ
    by_cases hom : (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).1 = cOff ∨
        (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).1 = cMid
    · exact qg (offmid_grule_tgt hσ _ _ _ hom)
    · refine hOff l hev hidle (Or.inr hc) σ hσ htg ?_
      revert hout hne hom
      generalize (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).1 = c; revert c; decide
  · exact hAl l hev hidle (Or.inl hc)
  · exact hAl l hev hidle (Or.inr hc)
  · -- align2
    exact qg (fl_gfix hσ _ _ _ (by rw [hc, PhaseCertArrStepWinOff.sh_al2]))
  · exact hMv1 l hev hidle hc
  · -- move2: high
    refine ⟨fl_high r x y t₀ t hA0 l ?_, hMv23 l hev hidle (Or.inl hc)⟩
    obtain ⟨e, -, -, -, hid⟩ := hDg.2.2.2.2.1 l (by rw [hC, hc])
    have hpos : r.posAt (t + 1) l 1 = lpY r x t₀ + 1 := by
      rw [hid (fl_nm inst r d hadm t l hev hidle)]; simp
    refine fl_res_hi r (t + 1) l _ (by linarith) ?_
    rw [htg, hc, PhaseCertArrExp.g_snd, flip_apply1]
    rcases PhaseCertArrDodge.dg_mv2 (flipX σ (r.posAt t l)) (flipO σ (viewAt r t l)) with
      ⟨hT, he⟩ | he
    · rw [he, PhaseCertArrDodge.dg_v1]
      have h1 := PrefreeGeo.al_topY (flipO σ (viewAt r t l))
        (sgn (flipX σ (r.posAt t l) 0 - cx (flipO σ (viewAt r t l))))
      rw [(PhaseCertArrDodge.dg_view W t ht le_rfl l hσ hT).1] at h1
      have h2 := le_max_left (topY (flipO σ (viewAt r t l))
        (sgn (flipX σ (r.posAt t l) 0 - cx (flipO σ (viewAt r t l)))))
        (pY (flipO σ (viewAt r t l)) + 1)
      change _ ≤ h3Y _ _ at h2
      linarith
    · rw [he]; simp only [flip_apply1]; rw [← hP l]; linarith
  · refine ⟨fl_high r x y t₀ t hA0 l ?_, hMv23 l hev hidle (Or.inr hc)⟩
    have hpos : lpY r x t₀ ≤ r.posAt (t + 1) l 1 := (hDg.2.2.2.2.2.1 l (by rw [hC, hc])).1
    refine fl_res_hi r (t + 1) l _ (by linarith) ?_
    rw [htg, hc, PhaseCertArrExp.g_snd, flip_apply1]
    rcases PhaseCertArrDodge.dg_mv3 (flipX σ (r.posAt t l)) (flipO σ (viewAt r t l)) with
      ⟨hT, he⟩ | he
    · rw [he, PhaseCertArrDodge.dg_v1]
      have h1 := PrefreeGeo.al_topY (flipO σ (viewAt r t l))
        (sgn (flipX σ (r.posAt t l) 0 - cx (flipO σ (viewAt r t l))))
      rw [(PhaseCertArrDodge.dg_view W t ht le_rfl l hσ hT).1] at h1
      linarith
    · rw [he]; simp only [flip_apply1]; rw [← hP l]; linarith
  · exact qg (fl_gfix hσ _ _ _ (by rw [hc, PrefreeGeo.al_mv4]))
  · -- vertex
    rcases PhaseCertArrExp.ra_vertex_out (flipX σ (r.posAt t l)) (flipO σ (viewAt r t l)) with
      ⟨-, he⟩ | ⟨he1, -, -, -, he⟩
    · exact qg (fl_gfix hσ _ _ _ (by rw [hc]; exact he))
    · have hpos : lpY r x t₀ ≤ r.posAt (t + 1) l 1 := hRs.2.2.1 l (by rw [hC, hc]; decide)
      refine ⟨fl_high r x y t₀ t hA0 l (fl_res_hi r (t + 1) l _ (by linarith) ?_), ?_⟩
      · rw [htg, hc, PhaseCertArrExp.g_snd, flip_apply1, he, PhaseCertArrDodge.dg_v1,
          flip_apply1, ← hP l]; linarith
      · have hfire : (gRule σ (r.posAt t l) cVertex (viewAt r t l)).1 = cEmove := by
          rw [PhaseCertArrExp.g_fst]; exact he1
        have hpv : PivPart r x y t₀ t := (hH t ht le_rfl).2.2.1
        have := PhaseCertArrExp.h2v_cols (Nat.le_succ t) hent' hpv l σ hσ hfire
        exact fl_vac r x y t₀ t hX (Or.inl (by rw [hC, this.1]; decide)) l
  · exact qg (fl_gfix hσ _ _ _ (by rw [hc, PrefreeGeo.al_emove]))
  · exact qg (fl_gfix hσ _ _ _ (PhaseCertArrPiv.ap_rule_fix _ _ _ (by rw [hc]; simp)))
  · exact qg (fl_gfix hσ _ _ _ (PhaseCertArrPiv.ap_rule_fix _ _ _ (by
      rcases hc with hc | hc <;> rw [hc] <;> simp)))
  · -- expansion
    have hl := pivl (by rw [hc]; decide)
    refine ⟨fl_high r x y t₀ t hA0 l (hpivhi hl), ?_⟩
    refine fl_vac r x y t₀ t hX ?_ l
    rcases hl with rfl | rfl
    · left; rw [hC, hc]; decide
    · right; rw [hC, hc]; decide
  · exact qg (fl_gfix hσ _ _ _ (PhaseCertArrPiv.ap_rule_fix _ _ _ (by rw [hc]; simp)))
  · exact qg (fl_gfix hσ _ _ _ (PhaseCertArrPiv.ap_rule_fix _ _ _ (by rw [hc]; simp)))

/-- A segment between two points at least `B` out on side `e` stays there. -/
theorem fl_seg {p z w : P} {e c B : ℝ} (hp : B ≤ e * (p 0 - c)) (hz : B ≤ e * (z 0 - c))
    (hw : w ∈ segment ℝ p z) : B ≤ e * (w 0 - c) := by
  obtain ⟨τ, h0, h1, hτ⟩ := PhaseCertArrExp.seg_coord hw
  rw [hτ 0]
  have : e * (p 0 + τ * (z 0 - p 0) - c) = (1 - τ) * (e * (p 0 - c)) + τ * (e * (z 0 - c)) := by
    ring
  rw [this]; nlinarith

open PhaseCertArrDodge PhaseCertPostLookMv in
/-- **H3**: at an idle *Look* of a `move2`/`move3` robot `l`, its new reservation is clear of
every `DodgePath` path: `l` dodges on the other side (`DodgeExcl`), at least `3` off the centre
line (`h2`, `h3`, `u_k`), while the dodge path of a `move1` robot stays strictly on its side. -/
theorem fl_mv23 {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ)
    (ht : t₀ ≤ t) (W : DgW inst r d x y t₀ t) (hWt : Win r x y t₀ t) (l : Fin k)
    (hev : r.ev t = .look l) (hidle : (r.state t).phase l = .idle)
    (hc : colAt r t l = cMv2 ∨ colAt r t l = cMv3) :
    ∀ j, j ≠ l → colAt r (t + 1) j = cMv1 → (r.state (t + 1)).phase j = .idle →
      ∀ e : ℝ, (e = 1 ∨ e = -1) → 0 < e * (r.posAt (t + 1) j 0 - cxAt r x y (t + 1)) →
      ∀ z ∈ segment ℝ (r.posAt (t + 1) j) !₂[cxAt r x y (t + 1) + 3 * e, lpY r x t₀ + 1],
        ∀ q ∈ res r (t + 1) l, 2 ≤ dist z q ∧
          ((z = r.posAt (t + 1) j ∧ q = r.posAt (t + 1) l) ∨ 2 < dist z q) := by
  have hP := fun m => (fl_look r t l hev m).1
  have hC := fun m => (fl_look r t l hev m).2
  have hcx : cxAt r x y (t + 1) = cxAt r x y t := by unfold cxAt; rw [hP x, hP y]
  have hmv : colAt r t l ∈ mvFam := by rcases hc with h | h <;> rw [h] <;> decide
  obtain ⟨el, hel, hsl, hoth, -⟩ := hWt.2.2.2.1 l hmv
  have hR := dg_rad W t ht le_rfl
  -- the new reservation of `l` is at least `3` out on side `el`
  have hpos : 3 ≤ el * (r.posAt t l 0 - cxAt r x y t) ∧
      (tgt r (t + 1) l = r.posAt (t + 1) l ∨ 3 ≤ el * (tgt r (t + 1) l 0 - cxAt r x y t)) := by
    rcases hc with hc | hc
    · have h2 := pm_h2 W t ht le_rfl l hc hidle el hel hsl
      refine ⟨by rw [h2.1], ?_⟩
      rcases fl_tgt inst r d hadm t l hev hidle with h | ⟨σ, hσ, htg⟩
      · exact Or.inl h
      obtain ⟨T, hT⟩ := pm_top_exists W t ht le_rfl el
      have hTl := pm_top_le W t ht le_rfl l el hel hmv hsl T hT
      have hv := fun hTP => pm_view W t ht le_rfl l el hel hmv hsl T hT (Or.inl h2) σ hσ hTP
      rcases pm_rule2 hσ hel hsl hv with ⟨-, he⟩ | ⟨he, -⟩
      · left; rw [htg, hc, PhaseCertArrExp.g_snd, he, hP]
      · right
        rw [htg, hc, PhaseCertArrExp.g_snd, he]
        have := pm_sqrt hR (τ := max T (lpY r x t₀ + 1) - lpY r x t₀)
          (by linarith [le_max_right T (lpY r x t₀ + 1)])
          (sub_le_iff_le_add.2 (max_le (by linarith) (by linarith)))
        linarith
    · obtain ⟨T, hT, -, hid⟩ := pm_h3 W t ht le_rfl l el hel hc hsl
      have h3 := hid (fun z hz => by rw [hidle] at hz; cases hz)
      have hTl := pm_top_le W t ht le_rfl l el hel hmv hsl T hT
      have hs1 := pm_sqrt hR (τ := max T (lpY r x t₀ + 1) - lpY r x t₀)
        (by linarith [le_max_right T (lpY r x t₀ + 1)])
        (sub_le_iff_le_add.2 (max_le (by linarith) (by linarith)))
      refine ⟨by rw [h3.1]; linarith, ?_⟩
      rcases fl_tgt inst r d hadm t l hev hidle with h | ⟨σ, hσ, htg⟩
      · exact Or.inl h
      have hv := fun hTP => pm_view W t ht le_rfl l el hel hmv hsl T hT (Or.inr h3) σ hσ hTP
      rcases pm_rule3 hσ hel hsl hv with he | ⟨he, -⟩
      · left; rw [htg, hc, PhaseCertArrExp.g_snd, he, hP]
      · right
        rw [htg, hc, PhaseCertArrExp.g_snd, he]
        have := (pm_sqrt4 hR (by linarith [hT.1]) (by linarith : T - lpY r x t₀ ≤ radAt r x y t - 4)).1
        have e3 : T + 3 - lpY r x t₀ = T - lpY r x t₀ + 3 := by ring
        rw [e3]; linarith
  intro j hjl hcj _ e he hje z hz q hq
  rw [hC j] at hcj
  rw [hP j, hcx] at hje hz
  have hjm : colAt r t j ∈ mvFam := by rw [hcj]; decide
  have hnj := hoth j hjl hjm
  have heq : e = -el := pm_sgn_neg hel he hnj hje
  -- `q` is at least `3` out on side `el`
  have hq3 : 3 ≤ el * (q 0 - cxAt r x y t) := by
    obtain ⟨h1, h2⟩ := hpos
    unfold res at hq
    rw [hP l] at hq
    rcases h2 with h2 | h2
    · rw [h2, hP l, segment_same] at hq
      rw [Set.mem_singleton_iff.1 hq]; exact h1
    · exact fl_seg h1 h2 hq
  -- `z` is strictly out on side `e`
  have hz0 : 0 ≤ e * (z 0 - cxAt r x y t) := by
    refine fl_seg hje.le ?_ hz
    rcases he with rfl | rfl <;> simp
  have hd := pm_dx he z q
  have : 2 < dist z q := by
    have : e * (z 0 - q 0) = e * (z 0 - cxAt r x y t) + el * (q 0 - cxAt r x y t) := by
      rw [heq]; rcases hel with rfl | rfl <;> ring
    linarith
  exact ⟨this.le, Or.inr this⟩

/-! ## Two segments clear at their ends are clear (plane geometry, for C3) -/

/-- Sliding two parameters along a common step exits the unit square at a boundary point. Starting from `s u ∈ [0, 1]` with steps `ds du`, if the full step does not keep both `s + ds` and `u + du` in `[0, 1]` (`hQ`), then some `T ∈ [0, 1]` keeps both `s + T * ds` and `u + T * du` in `[0, 1]` while at least one of them is exactly `0` or `1`. -/
theorem SegSeg.rl_exit (s u ds du : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hQ : ¬ ((0 ≤ s + ds ∧ s + ds ≤ 1) ∧ (0 ≤ u + du ∧ u + du ≤ 1))) :
    ∃ T : ℝ, 0 ≤ T ∧ T ≤ 1 ∧ (0 ≤ s + T * ds ∧ s + T * ds ≤ 1) ∧
      (0 ≤ u + T * du ∧ u + T * du ≤ 1) ∧
      (s + T * ds = 0 ∨ s + T * ds = 1 ∨ u + T * du = 0 ∨ u + T * du = 1) := by
  let F : ℝ → ℝ := fun T =>
    min (min (s + T * ds) (1 - (s + T * ds))) (min (u + T * du) (1 - (u + T * du)))
  have hc : ContinuousOn F (Set.Icc 0 1) := by
    apply Continuous.continuousOn; fun_prop
  have h0 : 0 ≤ F 0 := by
    simp only [F, zero_mul, add_zero]
    exact le_min (le_min hs0 (by linarith)) (le_min hu0 (by linarith))
  have h1 : F 1 < 0 := by
    by_contra h
    push Not at h
    simp only [F, one_mul, le_min_iff] at h
    exact hQ ⟨⟨h.1.1, by linarith [h.1.2]⟩, ⟨h.2.1, by linarith [h.2.2]⟩⟩
  obtain ⟨T, ⟨hT0, hT1⟩, hFT⟩ :=
    intermediate_value_Icc' (zero_le_one : (0:ℝ) ≤ 1) hc ⟨h1.le, h0⟩
  have hge : 0 ≤ F T := hFT.ge
  simp only [F, le_min_iff] at hge
  refine ⟨T, hT0, hT1, ⟨hge.1.1, by linarith [hge.1.2]⟩, ⟨hge.2.1, by linarith [hge.2.2]⟩, ?_⟩
  simp only [F] at hFT
  rcases min_choice (min (s + T * ds) (1 - (s + T * ds))) (min (u + T * du) (1 - (u + T * du)))
    with h | h <;> rw [h] at hFT
  · rcases min_choice (s + T * ds) (1 - (s + T * ds)) with h' | h' <;> rw [h'] at hFT
    · exact Or.inl hFT
    · exact Or.inr (Or.inl (by linarith))
  · rcases min_choice (u + T * du) (1 - (u + T * du)) with h' | h' <;> rw [h'] at hFT
    · exact Or.inr (Or.inr (Or.inl hFT))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))

/-- Squared distance of the pair at parameters `(s, u)`. -/
def SegSeg.G (px py ax ay bx bY s u : ℝ) : ℝ :=
  (px + s * ax - u * bx) ^ 2 + (py + s * ay - u * bY) ^ 2

/-- The squared-distance function `SegSeg.G` at the linearly moved parameters `s + T * ds` and `u + T * du` is the same squared distance with the increments `ds * ax - du * bx` and `ds * ay - du * bY` scaled by `T`. This is just `SegSeg.G` unfolded and expanded. -/
theorem SegSeg.G_lin (px py ax ay bx bY s u ds du T : ℝ) :
    SegSeg.G px py ax ay bx bY (s + T * ds) (u + T * du) =
      (px + s * ax - u * bx + T * (ds * ax - du * bx)) ^ 2 +
        (py + s * ay - u * bY + T * (ds * ay - du * bY)) ^ 2 := by
  unfold SegSeg.G; ring

/-- The start pair: `s • a = 0` and `u • b = 0`. -/
def SegSeg.Zc (ax ay bx bY s u : ℝ) : Prop := s * ax = 0 ∧ s * ay = 0 ∧ u * bx = 0 ∧ u * bY = 0

/-- An interior pair whose squared distance is at most `4` and which can be slid along a direction `(es, eu)` that does not change the pair vector (`k1`, `k2`) and has one component equal to `2` (`he`) must in fact be at squared distance at least `4` and satisfy `SegSeg.Zc`. The hypothesis `hbd` gives clearance `4 ≤ SegSeg.G` at every boundary parameter, with `SegSeg.Zc` or strict clearance there. -/
theorem SegSeg.rl_slide (px py ax ay bx bY s u es eu : ℝ)
    (hs0 : 0 < s) (hs1 : s < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (k1 : es * ax - eu * bx = 0) (k2 : es * ay - eu * bY = 0) (he : es = 2 ∨ eu = 2)
    (hbd : ∀ s u, 0 ≤ s → s ≤ 1 → 0 ≤ u → u ≤ 1 → (s = 0 ∨ s = 1 ∨ u = 0 ∨ u = 1) →
      4 ≤ SegSeg.G px py ax ay bx bY s u ∧ (SegSeg.Zc ax ay bx bY s u ∨ 4 < SegSeg.G px py ax ay bx bY s u))
    (hle : SegSeg.G px py ax ay bx bY s u ≤ 4) :
    4 ≤ SegSeg.G px py ax ay bx bY s u ∧ SegSeg.Zc ax ay bx bY s u := by
  have hout : ∀ c : ℝ, (c = 1 ∨ c = -1) →
      ¬ ((0 ≤ s + c * es ∧ s + c * es ≤ 1) ∧ (0 ≤ u + c * eu ∧ u + c * eu ≤ 1)) := by
    intro c hc h
    rcases hc with rfl | rfl <;> rcases he with rfl | rfl <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]
  have key : ∀ c : ℝ, (c = 1 ∨ c = -1) → ∃ T, 0 < T ∧
      4 ≤ SegSeg.G px py ax ay bx bY s u ∧ SegSeg.Zc ax ay bx bY (s + T * (c * es)) (u + T * (c * eu)) := by
    intro c hc
    obtain ⟨T, hT0, hT1, hsT, huT, hbT⟩ := SegSeg.rl_exit s u (c * es) (c * eu) hs0.le hs1.le hu0.le
      hu1.le (hout c hc)
    have hG : SegSeg.G px py ax ay bx bY (s + T * (c * es)) (u + T * (c * eu)) =
        SegSeg.G px py ax ay bx bY s u := by
      rw [SegSeg.G_lin]; unfold SegSeg.G
      have e1 : c * es * ax - c * eu * bx = 0 := by linear_combination c * k1
      have e2 : c * es * ay - c * eu * bY = 0 := by linear_combination c * k2
      rw [e1, e2]; ring
    have hTpos : 0 < T := by
      rcases lt_or_eq_of_le hT0 with h | h
      · exact h
      · subst h; exfalso; rcases hbT with h | h | h | h <;> simp at h <;> linarith
    obtain ⟨h4, hZ⟩ := hbd _ _ hsT.1 hsT.2 huT.1 huT.2 hbT
    rw [hG] at h4 hZ
    refine ⟨T, hTpos, h4, ?_⟩
    rcases hZ with hZ | hZ
    · exact hZ
    · linarith
  obtain ⟨T1, hT1, h4, z1⟩ := key 1 (Or.inl rfl)
  obtain ⟨T2, hT2, -, z2⟩ := key (-1) (Or.inr rfl)
  refine ⟨h4, ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := z1
  obtain ⟨b1, b2, b3, b4⟩ := z2
  have hsum : 0 < T1 + T2 := by linarith
  have q : ∀ x y : ℝ, (s + T1 * (1 * es)) * x = 0 → (s + T2 * (-1 * es)) * x = 0 →
      s * x = 0 := by
    intro x y h1 h2
    have : (T1 + T2) * (es * x) = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linear_combination h1 - T1 * h
  have q' : ∀ x : ℝ, (u + T1 * (1 * eu)) * x = 0 → (u + T2 * (-1 * eu)) * x = 0 →
      u * x = 0 := by
    intro x h1 h2
    have : (T1 + T2) * (eu * x) = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linear_combination h1 - T1 * h
  exact ⟨q ax 0 a1 b1, q ay 0 a2 b2, q' bx a3 b3, q' bY a4 b4⟩

/-- **Two segments**: from the boundary of the parameter square to all of it, when the
two segments do not meet. -/
theorem SegSeg.rl_main (px py ax ay bx bY : ℝ)
    (hbd : ∀ s u, 0 ≤ s → s ≤ 1 → 0 ≤ u → u ≤ 1 → (s = 0 ∨ s = 1 ∨ u = 0 ∨ u = 1) →
      4 ≤ SegSeg.G px py ax ay bx bY s u ∧ (SegSeg.Zc ax ay bx bY s u ∨ 4 < SegSeg.G px py ax ay bx bY s u))
    (hE : ∀ s u, 0 ≤ s → s ≤ 1 → 0 ≤ u → u ≤ 1 → 0 < SegSeg.G px py ax ay bx bY s u) :
    ∀ s u, 0 ≤ s → s ≤ 1 → 0 ≤ u → u ≤ 1 →
      4 ≤ SegSeg.G px py ax ay bx bY s u ∧ (SegSeg.Zc ax ay bx bY s u ∨ 4 < SegSeg.G px py ax ay bx bY s u) := by
  intro s u hs0 hs1 hu0 hu1
  by_cases hb : s = 0 ∨ s = 1 ∨ u = 0 ∨ u = 1
  · exact hbd s u hs0 hs1 hu0 hu1 hb
  push Not at hb
  obtain ⟨b1, b2, b3, b4⟩ := hb
  have hs0' : 0 < s := lt_of_le_of_ne hs0 (Ne.symm b1)
  have hs1' : s < 1 := lt_of_le_of_ne hs1 b2
  have hu0' : 0 < u := lt_of_le_of_ne hu0 (Ne.symm b3)
  have hu1' : u < 1 := lt_of_le_of_ne hu1 b4
  by_cases hlt : 4 < SegSeg.G px py ax ay bx bY s u
  · exact ⟨hlt.le, Or.inr hlt⟩
  push Not at hlt
  by_cases hD : bx * ay - ax * bY = 0
  · -- the two segments are parallel: slide along the kernel direction
    by_cases ha : ax = 0 ∧ ay = 0
    · obtain ⟨h, z⟩ := SegSeg.rl_slide px py ax ay bx bY s u 2 0 hs0' hs1' hu0' hu1'
        (by rw [ha.1]; ring) (by rw [ha.2]; ring) (Or.inl rfl) hbd hlt
      exact ⟨h, Or.inl z⟩
    · have hn : 0 < ax ^ 2 + ay ^ 2 := by
        rcases not_and_or.1 ha with h | h
        · have := sq_pos_of_ne_zero h; positivity
        · have := sq_pos_of_ne_zero h; positivity
      set N := ax ^ 2 + ay ^ 2
      have hN : N ≠ 0 := hn.ne'
      obtain ⟨h, z⟩ := SegSeg.rl_slide px py ax ay bx bY s u (2 * (ax * bx + ay * bY) / N) 2
        hs0' hs1' hu0' hu1'
        (by field_simp; linear_combination (-2 * ay) * hD)
        (by field_simp; linear_combination (2 * ax) * hD)
        (Or.inr rfl) hbd hlt
      exact ⟨h, Or.inl z⟩
  · exfalso
    set vx := px + s * ax - u * bx
    set vy := py + s * ay - u * bY
    set ds := (-bY * vx + bx * vy) / (bx * ay - ax * bY)
    set du := (-ay * vx + ax * vy) / (bx * ay - ax * bY)
    have k1 : ds * ax - du * bx = vx := by
      rw [show ds * ax - du * bx = ((-bY * vx + bx * vy) * ax - (-ay * vx + ax * vy) * bx) /
        (bx * ay - ax * bY) by simp only [ds, du]; ring, div_eq_iff hD]; ring
    have k2 : ds * ay - du * bY = vy := by
      rw [show ds * ay - du * bY = ((-bY * vx + bx * vy) * ay - (-ay * vx + ax * vy) * bY) /
        (bx * ay - ax * bY) by simp only [ds, du]; ring, div_eq_iff hD]; ring
    have hQ : ¬ ((0 ≤ s + -ds ∧ s + -ds ≤ 1) ∧ (0 ≤ u + -du ∧ u + -du ≤ 1)) := by
      rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have h := hE _ _ h1 h2 h3 h4
      have e := SegSeg.G_lin px py ax ay bx bY s u ds du (-1)
      simp only [neg_one_mul] at e
      rw [e, k1, k2] at h
      simp only [vx, vy] at h
      nlinarith
    obtain ⟨T, hT0, hT1, hsT, huT, hbT⟩ := SegSeg.rl_exit s u (-ds) (-du) hs0 hs1 hu0 hu1 hQ
    have hG : SegSeg.G px py ax ay bx bY (s + T * -ds) (u + T * -du) =
        (1 - T) ^ 2 * SegSeg.G px py ax ay bx bY s u := by
      have e := SegSeg.G_lin px py ax ay bx bY s u ds du (-T)
      simp only [neg_mul, mul_neg] at e ⊢
      rw [e, k1, k2]; unfold SegSeg.G; simp only [vx, vy]; ring
    obtain ⟨h4, -⟩ := hbd _ _ hsT.1 hsT.2 huT.1 huT.2 hbT
    rw [hG] at h4
    have hpos := hE s u hs0 hs1 hu0 hu1
    have hT : T = 0 := by
      by_contra hT
      have hTp : 0 < T := lt_of_le_of_ne hT0 (Ne.symm hT)
      have : (1 - T) ^ 2 < 1 := by nlinarith
      nlinarith
    subst hT
    rcases hbT with h | h | h | h <;> simp at h <;> linarith

/-- For a nonnegative real `d`, being at least `2` is the same as its square being at least `4`. -/
theorem SegSeg.sq_two_le {d : ℝ} (h : 0 ≤ d) : 2 ≤ d ↔ 4 ≤ d ^ 2 := by
  constructor
  · intro h2; nlinarith
  · intro h4; by_contra h2; push Not at h2; nlinarith

/-- For a nonnegative real `d`, being strictly greater than `2` is the same as its square being strictly greater than `4`. -/
theorem SegSeg.sq_two_lt {d : ℝ} (h : 0 ≤ d) : 2 < d ↔ 4 < d ^ 2 := by
  constructor
  · intro h2; nlinarith
  · intro h4; by_contra h2; push Not at h2; nlinarith

/-- **Clearance of two segments from clearance at their ends** (plane geometry): if two
disjoint segments `[p, p']` and `[q, q']` are clear in the reservation form at their ends
(each start against the other segment, touching only the other start; each far end strictly
more than `2` from the other segment), then every pair of their points is. -/
theorem SegSeg.seg_pair_clear {p p' q q' : P}
    (hA : ∀ w ∈ segment ℝ q q', 2 ≤ dist p w ∧ (w = q ∨ 2 < dist p w))
    (hB : ∀ z ∈ segment ℝ p p', 2 ≤ dist z q ∧ (z = p ∨ 2 < dist z q))
    (hC : ∀ w ∈ segment ℝ q q', 2 < dist p' w)
    (hD : ∀ z ∈ segment ℝ p p', 2 < dist z q')
    (hE : ∀ z ∈ segment ℝ p p', ∀ w ∈ segment ℝ q q', z ≠ w) :
    ∀ z ∈ segment ℝ p p', ∀ w ∈ segment ℝ q q',
      2 ≤ dist z w ∧ ((z = p ∧ w = q) ∨ 2 < dist z w) := by
  set px := p 0 - q 0
  set py := p 1 - q 1
  set ax := p' 0 - p 0
  set ay := p' 1 - p 1
  set bx := q' 0 - q 0
  set bY := q' 1 - q 1
  let Z : ℝ → P := fun s => p + s • (p' - p)
  let W : ℝ → P := fun u => q + u • (q' - q)
  have hZ0 : ∀ s, Z s 0 = p 0 + s * ax := by intro s; simp [Z, ax]
  have hZ1 : ∀ s, Z s 1 = p 1 + s * ay := by intro s; simp [Z, ay]
  have hW0 : ∀ u, W u 0 = q 0 + u * bx := by intro u; simp [W, bx]
  have hW1 : ∀ u, W u 1 = q 1 + u * bY := by intro u; simp [W, bY]
  have hZm : ∀ s, 0 ≤ s → s ≤ 1 → Z s ∈ segment ℝ p p' := by
    intro s h0 h1; rw [segment_eq_image']; exact ⟨s, ⟨h0, h1⟩, rfl⟩
  have hWm : ∀ u, 0 ≤ u → u ≤ 1 → W u ∈ segment ℝ q q' := by
    intro u h0 h1; rw [segment_eq_image']; exact ⟨u, ⟨h0, h1⟩, rfl⟩
  have hd : ∀ s u, dist (Z s) (W u) ^ 2 = SegSeg.G px py ax ay bx bY s u := by
    intro s u; rw [pc_dist_sq, hZ0, hZ1, hW0, hW1]; unfold SegSeg.G; ring
  have hZp : ∀ s, Z s = p ↔ (s * ax = 0 ∧ s * ay = 0) := by
    intro s; constructor
    · intro h
      have e0 := congrArg (fun v : P => v 0) h
      have e1 := congrArg (fun v : P => v 1) h
      simp only [hZ0, hZ1] at e0 e1
      constructor <;> linarith
    · rintro ⟨h0, h1⟩; apply point_ext <;> simp only [hZ0, hZ1] <;> linarith
  have hWq : ∀ u, W u = q ↔ (u * bx = 0 ∧ u * bY = 0) := by
    intro u; constructor
    · intro h
      have e0 := congrArg (fun v : P => v 0) h
      have e1 := congrArg (fun v : P => v 1) h
      simp only [hW0, hW1] at e0 e1
      constructor <;> linarith
    · rintro ⟨h0, h1⟩; apply point_ext <;> simp only [hW0, hW1] <;> linarith
  have hZc : ∀ s u, SegSeg.Zc ax ay bx bY s u ↔ (Z s = p ∧ W u = q) := by
    intro s u; rw [hZp, hWq]; unfold SegSeg.Zc; tauto
  have Z0 : Z 0 = p := by simp [Z]
  have Z1 : Z 1 = p' := by simp [Z]
  have W0 : W 0 = q := by simp [W]
  have W1 : W 1 = q' := by simp [W]
  have main := SegSeg.rl_main px py ax ay bx bY ?_ ?_
  · intro z hz w hw
    rw [segment_eq_image'] at hz hw
    obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hz
    obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := hw
    obtain ⟨h4, hz⟩ := main s u hs0 hs1 hu0 hu1
    have hdz := dist_nonneg (x := Z s) (y := W u)
    rw [← hd] at h4 hz
    refine ⟨(SegSeg.sq_two_le hdz).2 h4, ?_⟩
    rcases hz with hz | hz
    · exact Or.inl ((hZc s u).1 hz)
    · exact Or.inr ((SegSeg.sq_two_lt hdz).2 hz)
  · intro s u hs0 hs1 hu0 hu1 hb
    have hdz := dist_nonneg (x := Z s) (y := W u)
    rw [← hd]
    rcases hb with rfl | rfl | rfl | rfl
    · obtain ⟨h1, h2⟩ := hA _ (hWm u hu0 hu1)
      rw [← Z0] at h1 h2
      refine ⟨(SegSeg.sq_two_le hdz).1 h1, ?_⟩
      rcases h2 with h | h
      · exact Or.inl ((hZc 0 u).2 ⟨Z0, h⟩)
      · exact Or.inr ((SegSeg.sq_two_lt hdz).1 h)
    · have h := hC _ (hWm u hu0 hu1)
      rw [← Z1] at h
      exact ⟨((SegSeg.sq_two_lt hdz).1 h).le, Or.inr ((SegSeg.sq_two_lt hdz).1 h)⟩
    · obtain ⟨h1, h2⟩ := hB _ (hZm s hs0 hs1)
      rw [← W0] at h1
      refine ⟨(SegSeg.sq_two_le hdz).1 h1, ?_⟩
      rcases h2 with h | h
      · exact Or.inl ((hZc s 0).2 ⟨h, W0⟩)
      · rw [← W0] at h; exact Or.inr ((SegSeg.sq_two_lt hdz).1 h)
    · have h := hD _ (hZm s hs0 hs1)
      rw [← W1] at h
      exact ⟨((SegSeg.sq_two_lt hdz).1 h).le, Or.inr ((SegSeg.sq_two_lt hdz).1 h)⟩
  · intro s u hs0 hs1 hu0 hu1
    rw [← hd]
    have := hE _ (hZm s hs0 hs1) _ (hWm u hu0 hu1)
    have := dist_pos.2 this
    positivity


open PhaseCertArrDodge in
/-- **The new reservation of a `move1` robot after its idle *Look***: it lies on its
`DodgePath` segment to `h2 = (cx + 3 e, L_p + 1)` (it stays, or `mvRule` sends it to `h2`). -/
theorem fl_mv1_path {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ)
    (ht : t₀ ≤ t) (W : DgW inst r d x y t₀ t) (l : Fin k) (hev : r.ev t = .look l)
    (hidle : (r.state t).phase l = .idle) (hc : colAt r t l = cMv1) (el : ℝ)
    (hel : el = 1 ∨ el = -1) (hsl : 0 < el * (r.posAt t l 0 - cxAt r x y t)) :
    res r (t + 1) l ⊆
      segment ℝ (r.posAt t l) !₂[cxAt r x y t + 3 * el, lpY r x t₀ + 1] := by
  have hP := (fl_look r t l hev l).1
  intro q hq
  unfold res at hq; rw [hP] at hq
  rcases fl_tgt inst r d hadm t l hev hidle with h | ⟨σ, hσ, htg⟩
  · rw [h, hP, segment_same, Set.mem_singleton_iff] at hq
    rw [hq]; exact left_mem_segment ℝ _ _
  · rw [htg, hc, PhaseCertArrExp.g_snd] at hq
    rcases dg_mv1 (flipX σ (r.posAt t l)) (flipO σ (viewAt r t l)) with ⟨hT, he⟩ | he
    · rw [he] at hq
      obtain ⟨hpY, hcx, -⟩ := dg_view W t ht le_rfl l hσ hT
      have hs := dg_sgn hσ hel hsl
      have e : flipX σ (!₂[cx (flipO σ (viewAt r t l)) +
            3 * sgn (flipX σ (r.posAt t l) 0 - cx (flipO σ (viewAt r t l))),
            pY (flipO σ (viewAt r t l)) + 1] : P) =
          !₂[cxAt r x y t + 3 * el, lpY r x t₀ + 1] := by
        rw [hpY, hcx, flip_apply0, hs]
        apply point_ext
        · rw [flip_apply0]; simp only [Matrix.cons_val_zero]
          linear_combination (cxAt r x y t + 3 * el) * sq_sigma hσ
        · rw [flip_apply1]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [e] at hq; exact hq
    · rw [he] at hq
      simp only at hq
      rw [Bridge.fb_flip_flip hσ, segment_same, Set.mem_singleton_iff] at hq
      rw [hq]; exact left_mem_segment ℝ _ _

open PhaseCertArrDodge PhaseCertPostLookMv in
/-- **C3, the dodger part (PROVED)**: at an idle *Look* of a `move1` robot `l`, its new
reservation is clear of the `DodgePath` path of every other idle `move1` robot `j`.  The two
robots dodge on opposite sides (`DodgeExcl`), so the two paths are disjoint; at their ends they
are clear by the two `DodgePath` clauses at `t` (each robot idle, its reservation its point) and
by the `6` between the two `h2`; `SegSeg.seg_pair_clear` closes the rest. -/
theorem fl_mv1_fld {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ)
    (ht : t₀ ≤ t) (W : DgW inst r d x y t₀ t) (hWt : Win r x y t₀ t) (l : Fin k)
    (hev : r.ev t = .look l) (hidle : (r.state t).phase l = .idle) (hc : colAt r t l = cMv1) :
    FLD r x y t₀ t l := by
  have hP := fun m => (fl_look r t l hev m).1
  have hC := fun m => (fl_look r t l hev m).2
  have hcx : cxAt r x y (t + 1) = cxAt r x y t := by unfold cxAt; rw [hP x, hP y]
  have hmv : colAt r t l ∈ mvFam := by rw [hc]; decide
  obtain ⟨el, hel, hsl, hoth, -⟩ := hWt.2.2.2.1 l hmv
  have hDP := hWt.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1
  have hsub := fl_mv1_path inst r d hadm x y t₀ t ht W l hev hidle hc el hel hsl
  intro j hjl hcj hidj e he hje z hz q hq
  rw [hC j] at hcj
  have hidj' : (r.state t).phase j = .idle := by
    rw [← (PhaseCertArrExp.unch_of inst r d hadm t (Or.inl hev) j hjl).2.2.1]; exact hidj
  rw [hP j, hcx] at hje hz
  rw [hP j, hP l]
  have hjm : colAt r t j ∈ mvFam := by rw [hcj]; decide
  have heq : e = -el := pm_sgn_neg hel he (hoth j hjl hjm) hje
  have hq' := hsub hq
  have side : ∀ (f : ℝ) (p : P), (f = 1 ∨ f = -1) → 0 < f * (p 0 - cxAt r x y t) →
      ∀ w ∈ segment ℝ p !₂[cxAt r x y t + 3 * f, lpY r x t₀ + 1],
        0 < f * (w 0 - cxAt r x y t) := by
    intro f p hf hp w hw
    have h3 : 0 < f * ((!₂[cxAt r x y t + 3 * f, lpY r x t₀ + 1] : P) 0 - cxAt r x y t) := by
      rw [dg_v0]; rcases hf with rfl | rfl <;> norm_num
    exact lt_of_lt_of_le (lt_min hp h3) (fl_seg (min_le_left _ _) (min_le_right _ _) hw)
  have hee : e * el = -1 := by rw [heq]; rcases hel with rfl | rfl <;> norm_num
  have hres : ∀ m, r.posAt t m ∈ res r t m := fun m => left_mem_segment ℝ _ _
  refine SegSeg.seg_pair_clear ?_ ?_ ?_ ?_ ?_ z hz q hq'
  · intro w hw
    obtain ⟨h1, h2⟩ := hDP l hc hidle el hel hsl j hjl w hw _ (hres j)
    rw [dist_comm] at h1 h2
    refine ⟨h1, ?_⟩
    rcases h2 with ⟨h, -⟩ | h
    · exact Or.inl h
    · exact Or.inr h
  · intro w hw
    obtain ⟨h1, h2⟩ := hDP j hcj hidj' e he hje l (Ne.symm hjl) w hw _ (hres l)
    refine ⟨h1, ?_⟩
    rcases h2 with ⟨h, -⟩ | h
    · exact Or.inl h
    · exact Or.inr h
  · intro w hw
    have h1 := side el _ hel hsl w hw
    have h2 := pm_dx he (!₂[cxAt r x y t + 3 * e, lpY r x t₀ + 1]) w
    rw [dg_v0] at h2
    have : e * (cxAt r x y t + 3 * e - w 0) = 3 * (e * e) - (e * el) * (el * (w 0 - cxAt r x y t)) := by
      rcases hel with rfl | rfl <;> ring
    have hee2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
    rw [this, hee2, hee] at h2
    linarith
  · intro w hw
    have h1 := side e _ he hje w hw
    have h2 := pm_dx he w (!₂[cxAt r x y t + 3 * el, lpY r x t₀ + 1])
    rw [dg_v0] at h2
    have : e * (w 0 - (cxAt r x y t + 3 * el)) = e * (w 0 - cxAt r x y t) - 3 * (e * el) := by
      ring
    rw [this, hee] at h2
    linarith
  · intro w hw w' hw' hww
    have h1 := side e _ he hje w hw
    have h2 := side el _ hel hsl w' hw'
    rw [hww] at h1
    have : e * (w' 0 - cxAt r x y t) = -(el * (w' 0 - cxAt r x y t)) := by rw [heq]; ring
    linarith

/-! ### C2: an idle `align1`/`align1o` *Look* (rulings W3721I, W3721J; scratch of 19 Dec,
lanes 1 and 3).  A quiet *Look* is `fl_quiet`.  Otherwise, against another aligner `i`, the last
executed selection levels are equal or at least `3` apart (`SelHist` (3)); in the second case both
paths are horizontal at heights `3` apart (`c2_split`).  The equal-level case (`flc_al_eq`) and the
dodger part (`flc_al_fld`) are the parts below. -/

/-- A segment between two points of one height stays at that height. -/
theorem c2_seg_h {a b z : P} {h : ℝ} (ha : a 1 = h) (hb : b 1 = h) (hz : z ∈ segment ℝ a b) :
    z 1 = h := by
  obtain ⟨τ, -, -, hτ⟩ := MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrExp.seg_coord hz
  rw [hτ 1, ha, hb]; ring

/-- **The new reservation of an aligner after its *Look*** is horizontal, at its height. -/
theorem c2_al1_res {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (l : Fin k)
    (hev : r.ev t = .look l) (hidle : (r.state t).phase l = .idle)
    (hc : colAt r t l = cAlign1 ∨ colAt r t l = cAlign1o) :
    ∀ q ∈ res r (t + 1) l, q 1 = r.posAt t l 1 := by
  have hP := (fl_look r t l hev l).1
  have hC := (fl_look r t l hev l).2
  have hnm : ∀ z : P, (r.state (t + 1)).phase l ≠ .moving z := by
    intro z hz
    rcases si_cases (r.state t) (r.adv t) (r.ev t) l (r.state (t + 1)) rfl with
      ⟨-, h1⟩ | ⟨-, -, -, h1⟩ | ⟨he, -⟩ | ⟨y, q, he, -⟩ | ⟨y, he, -⟩
    · rw [h1, hidle] at hz; cases hz
    · rw [h1] at hz; cases hz
    · rw [hev] at he; cases he
    · rw [hev] at he; cases he
    · rw [hev] at he; cases he
  have htg : tgt r (t + 1) l 1 = r.posAt (t + 1) l 1 := by
    cases hph : (r.state (t + 1)).phase l with
    | idle => unfold tgt; rw [hph]
    | moving z => exact absurd hph (hnm z)
    | looked a cf =>
      obtain ⟨hp1, hc1, σ, -, h⟩ := tgt_looked inst r d hadm (t + 1) l a cf hph
      rw [h, gRule_eq, flip_apply1, hc1, hC, hp1]
      have hc' : colAt r t l = cAlign1 ∨ colAt r t l = cAlign1o := hc
      rcases MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrDodge.dg_al1 (flipX σ (r.posAt (t + 1) l)) (colAt r t l) hc'
          (flipO σ (gviewF cf l)) with ⟨-, he⟩ | he
      · show (bRule _ _ (flipO σ (gviewF cf l))).2 1 = _
        rw [he]; simp [flip_apply1]
      · show (bRule _ _ (flipO σ (gviewF cf l))).2 1 = _
        rw [he, flip_apply1]
  intro q hq
  rw [← hP]
  exact c2_seg_h rfl htg hq

/-- Heights of an aligner from (P): its last executed selection `u`; idle at `g + 3`, moving to
`g + 3`. -/
theorem c2_height {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {t₀ s : ℕ} (hS : SelHist r t₀ s) (j : Fin k)
    (hc : colAt r s j = cAlign1 ∨ colAt r s j = cAlign1o) :
    ∃ u, SelRecE r t₀ s j u ∧
      ((∀ z : P, (r.state s).phase j ≠ .moving z) → r.posAt s j 1 = r.posAt u j 1 + 3) ∧
      ∀ z : P, (r.state s).phase j = .moving z → z 1 = r.posAt u j 1 + 3 := by
  obtain ⟨h1, h2, -, -⟩ := hS
  obtain ⟨u, hu⟩ := h2 j (by rcases hc with h | h <;> simp [h])
  have hw : colAt r s j ∈ waitingCol := by
    rcases hc with h | h <;> rw [h] <;> decide
  obtain ⟨-, -, hmv, hid⟩ := h1 j u hw hu
  exact ⟨u, hu, fun h => hid (Or.inl h), hmv⟩

/-- Two aligners' executed levels are equal or at least `3` apart (P, clause 3). -/
theorem c2_levels {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {t₀ s : ℕ} (hS : SelHist r t₀ s) (a b : Fin k) (hab : a ≠ b)
    (ha : colAt r s a ∈ waitingCol) (hb : colAt r s b ∈ waitingCol) (u v : ℕ)
    (hu : SelRecE r t₀ s a u) (hv : SelRecE r t₀ s b v) :
    r.posAt u a 1 = r.posAt v b 1 ∨ 3 ≤ |r.posAt u a 1 - r.posAt v b 1| := by
  obtain ⟨-, -, h3, -⟩ := hS
  have A := h3 a b hab ha hb _ _ (Or.inl ⟨u, hu, rfl⟩) (Or.inl ⟨v, hv, rfl⟩)
  have B := h3 b a (Ne.symm hab) hb ha _ _ (Or.inl ⟨v, hv, rfl⟩) (Or.inl ⟨u, hu, rfl⟩)
  rcases lt_trichotomy (r.posAt u a 1) (r.posAt v b 1) with h | h | h
  · right
    rw [abs_of_neg (by linarith)]
    by_contra hn; exact B ⟨h, by linarith⟩
  · exact Or.inl h
  · right
    rw [abs_of_pos (by linarith)]
    by_contra hn; exact A ⟨h, by linarith⟩

/-- **C2, level split** (ruling W3721I): at an idle *Look* at `t` of an aligner `l`, for every
other aligner `i` at `t + 1`, either the two last executed selection levels coincide, or the
new reservation of `l` is clear (strictly, by more than `2`) of `i`'s path, idle or moving. -/
theorem c2_split {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ)
    (hW : Win r x y t₀ t) (l : Fin k) (hev : r.ev t = .look l)
    (hidle : (r.state t).phase l = .idle)
    (hc : colAt r t l = cAlign1 ∨ colAt r t l = cAlign1o)
    (i : Fin k) (hil : i ≠ l) (hci : colAt r (t + 1) i = cAlign1 ∨ colAt r (t + 1) i = cAlign1o) :
    (∃ u v, SelRecE r t₀ t l u ∧ SelRecE r t₀ t i v ∧ r.posAt u l 1 = r.posAt v i 1) ∨
    ((r.state (t + 1)).phase i = .idle → ∀ X : ℝ,
      ∀ z ∈ segment ℝ (r.posAt (t + 1) i) !₂[X, r.posAt (t + 1) i 1],
        ∀ q ∈ res r (t + 1) l, 2 < dist z q) ∧
    (∀ w : P, (r.state (t + 1)).phase i = .moving w → ∀ X : ℝ,
      ∀ z ∈ segment ℝ w !₂[X, w 1], ∀ q ∈ res r (t + 1) l, 2 < dist z q) := by
  have hS := win_selHist hW
  have hPi := (fl_look r t l hev i).1
  have hCi := (fl_look r t l hev i).2
  have hphi : (r.state (t + 1)).phase i = (r.state t).phase i :=
    (MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrExp.unch_of inst r d hadm t (Or.inl hev) i hil).2.2.1
  rw [hCi] at hci
  obtain ⟨u, hu, hlid, -⟩ := c2_height hS l hc
  obtain ⟨v, hv, hiid, himv⟩ := c2_height hS i hci
  have hwl : colAt r t l ∈ waitingCol := by rcases hc with h | h <;> rw [h] <;> decide
  have hwi : colAt r t i ∈ waitingCol := by rcases hci with h | h <;> rw [h] <;> decide
  rcases c2_levels hS l i (Ne.symm hil) hwl hwi u v hu hv with heq | hgap
  · exact Or.inl ⟨u, v, hu, hv, heq⟩
  right
  have hl1 : r.posAt t l 1 = r.posAt u l 1 + 3 :=
    hlid (fun z hz => by rw [hidle] at hz; cases hz)
  have hres := c2_al1_res inst r d hadm t l hev hidle hc
  have key : ∀ (H : ℝ), H = r.posAt v i 1 + 3 → ∀ z : P, z 1 = H →
      ∀ q ∈ res r (t + 1) l, 2 < dist z q := by
    intro H hH z hz q hq
    have h1 := hres q hq
    have h2 := fl_dy z q
    rw [hz, h1, hH, hl1] at h2
    have : |r.posAt v i 1 + 3 - (r.posAt u l 1 + 3)| = |r.posAt u l 1 - r.posAt v i 1| := by
      rw [abs_sub_comm]; ring_nf
    rw [this] at h2
    linarith
  refine ⟨fun hid X z hz q hq => ?_, fun w hw X z hz q hq => ?_⟩
  · rw [hphi] at hid
    have hi1 : r.posAt t i 1 = r.posAt v i 1 + 3 :=
      hiid (fun z hz => by rw [hid] at hz; cases hz)
    refine key _ rfl z ?_ q hq
    exact c2_seg_h (by rw [hPi, hi1]) (by simp [hPi, hi1]) hz
  · rw [hphi] at hw
    have hw1 := himv w hw
    refine key _ rfl z ?_ q hq
    exact c2_seg_h hw1 (by simp [hw1]) hz

open PhaseCertArrLook PrefreeGeo in
/-- **C1, the selecting view** of a fresh selector: two pivots, on its secondary line. -/
theorem c1_view (p : P) (c : Col) (O : Finset (P × Col)) (hc : c = cOff ∨ c = cMid) (σ : ℝ)
    (hout : (gRule σ p c O).1 ∈ ({cAlign1, cMv1, cAlign1o} : Finset Col)) :
    TwoPiv (flipO σ O) ∧ flipX σ p 1 < pY (flipO σ O) ∧ flipX σ p 1 = secY (flipO σ O) ∧
      (gRule σ p c O).2 1 = p 1 + 3 := by
  have hb : (bRule (flipX σ p) c (flipO σ O)).1 ∈ dodgeFam := by
    have h : (bRule (flipX σ p) c (flipO σ O)).1 ∈ ({cAlign1, cMv1, cAlign1o} : Finset Col) :=
      hout
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h <;> rw [h] <;> decide
  obtain ⟨hT, hl, hs, hr⟩ := al_off _ _ _ hc hb
  refine ⟨hT, hl, hs, ?_⟩
  have e : (gRule σ p c O).2 = flipX σ (bRule (flipX σ p) c (flipO σ O)).2 := rfl
  rw [e, flip_apply1]
  rcases hr with ⟨-, h⟩ | ⟨-, -, h | h⟩ <;> rw [h]
  · rw [UpAngleFeas.upDest'_y _ _ _ (by norm_num), flip_apply1]
  · rw [al_up1, flip_apply1]
  · rw [al_up1, flip_apply1]

open PhaseCertArrLook in
/-- **C1, levels** of a fresh selector `l` (height `h`) against an aligner `i` with last
executed selection at `v` (level `g`): `g + 5 < h`, or `g + 3 = h`, or `g = h` with `i` still at
height `h` (`al_low`, `SelHist` (1), (3), (4)). -/
theorem c1_levels {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (ht : t₀ ≤ t)
    (l : Fin k) (hc : colAt r t l = cOff ∨ colAt r t l = cMid) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hout : (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).1 ∈
      ({cAlign1, cMv1, cAlign1o} : Finset Col))
    (i : Fin k) (hil : i ≠ l) (hci : colAt r t i = cAlign1 ∨ colAt r t i = cAlign1o) (v : ℕ)
    (hv : SelRecE r t₀ t i v) :
    r.posAt v i 1 + 5 < r.posAt t l 1 ∨ r.posAt v i 1 + 3 = r.posAt t l 1 ∨
      (r.posAt v i 1 = r.posAt t l 1 ∧ r.posAt t i 1 = r.posAt t l 1) := by
  have hS := win_selHist (W.win t ht le_rfl)
  obtain ⟨hT, -, hsec, -⟩ := c1_view _ _ _ hc σ hout
  have hD := (W.arr t ht le_rfl).2.2.2.2.1
  have hwi : colAt r t i ∈ waitingCol := by rcases hci with h | h <;> rw [h] <;> decide
  have hwl : colAt r t l ∈ waitingCol := by rcases hc with h | h <;> rw [h] <;> decide
  have hi5 : r.posAt t i 1 + 5 < lpY r x t₀ :=
    (hD.2.1 i (by rcases hci with h | h; exact Or.inl h; exact Or.inr (Or.inr h))).1
  have hlo : r.posAt t i 1 ≤ r.posAt t l 1 := by
    rcases al_low W t ht le_rfl l hσ hT hsec i with h | h
    · exact h
    · linarith
  have hgi := (hS.1 i v hwi hv).1
  by_cases hL : ∃ u, SelRecE r t₀ t l u
  · obtain ⟨u, hu⟩ := hL
    have hl3 : r.posAt t l 1 = r.posAt u l 1 + 3 :=
      (hS.1 l u hwl hu).2.2.2 (Or.inr ⟨by rcases hc with h | h <;> rw [h] <;> decide,
        by rcases hc with h | h <;> rw [h] <;> decide⟩)
    rcases c2_levels hS l i (Ne.symm hil) hwl hwi u v hu hv with h | h
    · right; left; linarith
    · rcases le_or_gt (r.posAt v i 1) (r.posAt u l 1) with h' | h'
      · rw [abs_of_nonneg (by linarith)] at h
        left; linarith
      · rw [abs_of_neg (by linarith)] at h
        right; right; constructor <;> linarith
  · push Not at hL
    have h4 := hS.2.2.2 l i (Ne.symm hil) hwl hL hwi (r.posAt v i 1) (Or.inl ⟨v, hv, rfl⟩)
    right; right; constructor <;> linarith

/-- **C1, aligner part, reduction to one line** (`c1_levels`): `FLA` for a fresh selector `l`
from the two equal-line cases; an aligner whose level `g` has `g + 5 < h` has its path at height
`g + 3 < h - 2`, below every point of the new reservation of `l` (`c1_view`: target at `h + 3`). -/
theorem flc_off_fla_of (k : ℕ) (inst : PlaneInstance k)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k)
    (x y : Fin k) (t₀ t : ℕ) (hxy : ({x, y} : Finset (Fin k)) = {a, b}) (ht : t₀ ≤ t)
    (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hinv : ∀ s ≤ t + 1, Inv r s)
    (hent : Entrants r {a, b} (t + 1))
    (hA : ArrInv r x y t₀ (t + 1))
    (l : Fin k) (hev : r.ev t = .look l)
    (hc : colAt r t l = cOff ∨ colAt r t l = cMid) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (htg : tgt r (t + 1) l = (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).2)
    (hout : (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).1 ∈
      ({cAlign1, cMv1, cAlign1o} : Finset Col))
    (hline : ∀ i v, i ≠ l → (colAt r t i = cAlign1 ∨ colAt r t i = cAlign1o) →
      SelRecE r t₀ t i v → (r.posAt v i 1 + 3 = r.posAt t l 1 ∨
        (r.posAt v i 1 = r.posAt t l 1 ∧ r.posAt t i 1 = r.posAt t l 1)) →
      ((r.state (t + 1)).phase i = .idle → ∀ p, (p = x ∨ p = y) →
        AlSideAt (r.posAt (t + 1) i 0) (cxAt r x y (t + 1)) (colAt r (t + 1) i)
          (r.posAt (t + 1) p 0) →
        ∀ z ∈ segment ℝ (r.posAt (t + 1) i)
            !₂[(r.posAt (t + 1) p 0 + cxAt r x y (t + 1)) / 2, r.posAt (t + 1) i 1],
          ∀ q ∈ res r (t + 1) l, 2 ≤ dist z q ∧
            ((z = r.posAt (t + 1) i ∧ q = r.posAt (t + 1) l) ∨ 2 < dist z q)) ∧
      (∀ w : P, (r.state (t + 1)).phase i = .moving w → ∀ p, (p = x ∨ p = y) →
        AlSideAt (w 0) (cxAt r x y (t + 1)) (colAt r (t + 1) i) (r.posAt (t + 1) p 0) →
        ∀ z ∈ segment ℝ w !₂[(r.posAt (t + 1) p 0 + cxAt r x y (t + 1)) / 2, w 1],
          ∀ q ∈ res r (t + 1) l, 2 ≤ dist z q ∧
            ((z = w ∧ q = r.posAt (t + 1) l) ∨ 2 < dist z q))) :
    FLA r x y t l := by
  have hent' : Entrants r {x, y} (t + 1) := by rw [hxy]; exact hent
  have W : PhaseCertArrLook.AlW inst r d x y t₀ t := by
    refine PhaseCertArrLook.al_mk hadm hH hWin hent' (fun s h0 hs hex => ?_)
      (fun s hs => hinv s (by omega))
    rcases Nat.lt_or_ge t s with h | h
    · obtain rfl : s = t + 1 := by omega
      exact hA.2.2.2.1.2.2.2.2.2.2.2 hex
    · obtain ⟨-, -, -, -, hD, -⟩ := hH s h0 h
      exact hD.2.2.2.2.2.2.2 hex
  have hS := win_selHist (hWin t ht le_rfl)
  have hlk : ∀ m, r.posAt (t + 1) m = r.posAt t m ∧ colAt r (t + 1) m = colAt r t m :=
    fun m => fl_look r t l hev m
  have hT3 := (c1_view _ _ _ hc σ hout).2.2.2
  have hqh : ∀ q ∈ res r (t + 1) l, r.posAt t l 1 ≤ q 1 :=
    fl_res_hi r (t + 1) l _ (by rw [(hlk l).1]) (by rw [htg, hT3]; linarith)
  -- an aligner `i` whose path is at height `H` with `H + 2 < h`
  have low : ∀ (H : ℝ), H + 2 < r.posAt t l 1 → ∀ z : P, z 1 = H →
      ∀ q ∈ res r (t + 1) l, 2 < dist z q := by
    intro H hH z hz q hq
    have h1 := hqh q hq
    have hdy := fl_dy z q
    have : 2 < |z 1 - q 1| := by rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
    linarith
  have hphase : ∀ i, i ≠ l → (r.state (t + 1)).phase i = (r.state t).phase i := fun i hil =>
    (PhaseCertArrExp.unch_of inst r d hadm t (Or.inl hev) i hil).2.2.1
  constructor
  · intro i hil hci hid p hp hside z hz q hq
    have hci' : colAt r t i = cAlign1 ∨ colAt r t i = cAlign1o := by rw [← (hlk i).2]; exact hci
    obtain ⟨v, hv, hvid, -⟩ := c2_height hS i hci'
    rcases c1_levels W ht l hc σ hσ hout i hil hci' v hv with hlo | hln
    · have hid' : (r.state t).phase i = .idle := by rw [← hphase i hil]; exact hid
      have hi3 := hvid (fun z hz => by rw [hid'] at hz; cases hz)
      have h2 := low (r.posAt v i 1 + 3) (by linarith) z
        (c2_seg_h (by rw [(hlk i).1, hi3]) (by rw [PhaseCertArrDodge.dg_v1, (hlk i).1, hi3]) hz) q hq
      exact ⟨h2.le, Or.inr h2⟩
    · exact (hline i v hil hci' hv hln).1 hid p hp hside z hz q hq
  · intro i w hil hci hmv p hp hside z hz q hq
    have hci' : colAt r t i = cAlign1 ∨ colAt r t i = cAlign1o := by rw [← (hlk i).2]; exact hci
    obtain ⟨v, hv, -, hvmv⟩ := c2_height hS i hci'
    rcases c1_levels W ht l hc σ hσ hout i hil hci' v hv with hlo | hln
    · have hmv' : (r.state t).phase i = .moving w := by rw [← hphase i hil]; exact hmv
      have hw3 := hvmv w hmv'
      have h2 := low (r.posAt v i 1 + 3) (by linarith) z
        (c2_seg_h hw3 (by rw [PhaseCertArrDodge.dg_v1, hw3]) hz) q hq
      exact ⟨h2.le, Or.inr h2⟩
    · exact (hline i v hil hci' hv hln).2 w hmv p hp hside z hz q hq

/-! ## A selector and the other robots of its line -/

open PhaseCertArrLook PhaseCertArrDodge PrefreeGeo in
/-- **A dodge *Look* sees that its side has room**: every `vertex` robot of the side of `j` is at
least `4` below the top of `S(t)`. A higher one would be seen (`PhaseCertArrStepWinDodge.bs_sees`), against the free-space
test of `DodgeSel`. -/
theorem ln_room {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (m : ℕ)
    (h0 : t₀ ≤ m) (hm : m ≤ t) (j : Fin k) (hom : colAt r m j = cOff ∨ colAt r m j = cMid) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hout : (gRule σ (r.posAt m j) (colAt r m j) (viewAt r m j)).1 = cMv1) (e : ℝ)
    (he : e = 1 ∨ e = -1) (hje : 0 < e * (r.posAt m j 0 - cxAt r x y m)) :
    PrefreeSel.Low r x y t₀ m e := by
  have hb : (bRule (flipX σ (r.posAt m j)) (colAt r m j) (flipO σ (viewAt r m j))).1 = cMv1 := hout
  obtain ⟨hT, -, hsec, hr⟩ := al_off _ _ _ hom (by rw [hb]; decide)
  have hS : DodgeSel (flipX σ (r.posAt m j)) (flipO σ (viewAt r m j)) := by
    rcases hr with ⟨hD, -⟩ | ⟨-, -, h | h⟩
    · exact hD
    · exfalso; rw [h] at hb; dsimp only at hb; exact absurd hb (by decide)
    · exfalso; rw [h] at hb; dsimp only at hb; exact absurd hb (by decide)
  have hA := W.arr m h0 hm
  have hE := al_E W m hm
  obtain ⟨⟨hpx, hpy⟩, -⟩ := PrefreeSel.mv1F hA (W.inv m hm) hE j hom _ ⟨σ, hσ, hout.symm, rfl⟩
  have hPF : AlPF r x y m := al_pf_of (al_piv W m h0 hm) (by
    rw [hpx, hpy]; rintro (h | h) <;> exact absurd h (by decide))
  have hjR := al_dsel W m h0 hm j hσ hT hS
  rw [al_abs he hje] at hjR
  have hlow := al_low W m h0 hm j hσ hT hsec
  have hR7 := al_rad W m h0 hm
  have hD := hA.2.2.2.2.1
  have hj5 : r.posAt m j 1 + 5 < lpY r x t₀ := by
    rcases hD.1 j hom with h | ⟨h, -⟩ <;> linarith
  have hP := hA.2.2.1
  have hRt := hA.2.2.2.1
  have hBO := PrefreeWindow.bandOut_of hA (W.al m h0 hm).1.2.2.2
  obtain ⟨hEm, -, -, hDE, -, -, -, hVL, -, -, -, -, -, hVH⟩ := W.win m h0 hm
  have hee := sq_sigma he
  obtain ⟨hcx, hrad, hpY⟩ := PrefreeSel.vw hA hE j hσ hT
  have hsg : sgn (flipX σ (r.posAt m j) 0 - cx (flipO σ (viewAt r m j))) = σ * e := by
    rw [hcx, flip_apply0]; exact al_sgn hσ he hje
  obtain ⟨-, -, -, hFS, hNM⟩ := hS
  rw [hsg] at hFS hNM
  -- the pivot of side `e`
  have hpv : ∃ w, (w = x ∨ w = y) ∧ e * (r.posAt m w 0 - cxAt r x y m) = radAt r x y m := by
    have key : ∀ w : Fin k, (r.posAt m w 0 - cxAt r x y m) ^ 2 = radAt r x y m ^ 2 →
        e * (r.posAt m w 0 - cxAt r x y m) = radAt r x y m ∨
          e * (r.posAt m w 0 - cxAt r x y m) = -radAt r x y m := by
      intro w h
      have h2 : (e * (r.posAt m w 0 - cxAt r x y m) - radAt r x y m) *
          (e * (r.posAt m w 0 - cxAt r x y m) + radAt r x y m) = 0 := by
        linear_combination h + (r.posAt m w 0 - cxAt r x y m) ^ 2 * hee
      rcases mul_eq_zero.1 h2 with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have hx : (r.posAt m x 0 - cxAt r x y m) ^ 2 = radAt r x y m ^ 2 := by
      unfold cxAt radAt; rw [div_pow, sq_abs]; ring
    rcases key x hx with h | h
    · exact ⟨x, Or.inl rfl, h⟩
    · refine ⟨y, Or.inr rfl, ?_⟩
      have : r.posAt m y 0 - cxAt r x y m = -(r.posAt m x 0 - cxAt r x y m) := by
        unfold cxAt; ring
      rw [this]; linarith
  obtain ⟨w, hw, hwe⟩ := hpv
  have hw1 : r.posAt m w 1 = lpY r x t₀ := by
    rcases hw with rfl | rfl
    · exact hP.2.2.1
    · exact hP.2.2.2.1
  -- sight of a robot `v` in the closed disc of side `e`, when no dodger other than `v` is there
  have sight : ∀ v, v ≠ x → v ≠ y → 3 / 2 ≤ e * (r.posAt m v 0 - cxAt r x y m) →
      lpY r x t₀ - 2 ≤ r.posAt m v 1 →
      (r.posAt m v 0 - cxAt r x y m) ^ 2 + (r.posAt m v 1 - lpY r x t₀) ^ 2 ≤ radAt r x y m ^ 2 →
      (∀ l, l ≠ v → colAt r m l ∈ mvFam → lpY r x t₀ - 2 < r.posAt m l 1 →
        ¬ 0 < e * (r.posAt m l 0 - cxAt r x y m)) → SeesFatBoundary (r.posAt m) j v := by
    intro v hvx hvy h32 hv1 hdisc hdg
    have hwv : w ≠ v := by rcases hw with rfl | rfl <;> [exact hvx.symm; exact hvy.symm]
    have hws := pc_sep_sq (W.sep m hm w v hwv)
    refine PhaseCertArrStepWinDodge.bs_sees (r.posAt m) j v he hR7 hje hjR hj5 h32 hv1 hdisc ?_ (fun l hlj hlv => ?_)
    · rw [← hwe]
      rw [hw1] at hws
      have e1 : (e * (r.posAt m w 0 - cxAt r x y m) - e * (r.posAt m v 0 - cxAt r x y m)) ^ 2 =
          (r.posAt m w 0 - r.posAt m v 0) ^ 2 := by
        linear_combination (r.posAt m w 0 - r.posAt m v 0) ^ 2 * hee
      rw [e1, show (r.posAt m v 1 - lpY r x t₀) ^ 2 = (lpY r x t₀ - r.posAt m v 1) ^ 2 by ring]
      exact hws
    rcases hlow l with h | hhi
    · exact Or.inl ⟨h, W.sep m hm l j hlj⟩
    right
    have hsm := W.sep m hm l v hlv
    have sq : (e * (r.posAt m l 0 - cxAt r x y m)) ^ 2 = (r.posAt m l 0 - cxAt r x y m) ^ 2 := by
      linear_combination (r.posAt m l 0 - cxAt r x y m) ^ 2 * hee
    have circ : (r.posAt m l 0 - cxAt r x y m) ^ 2 + (r.posAt m l 1 - lpY r x t₀) ^ 2 =
        radAt r x y m ^ 2 → lpY r x t₀ ≤ r.posAt m l 1 →
        r.posAt m l 1 + 1 ≤ lpY r x t₀ + radAt r x y m →
        (r.posAt m l 1 = lpY r x t₀ ∨ lpY r x t₀ + 3 ≤ r.posAt m l 1) →
        e * (r.posAt m l 0 - cxAt r x y m) ≤ -(3 / 2) ∨
        (0 < e * (r.posAt m l 0 - cxAt r x y m) ∧
          (r.posAt m l 0 - cxAt r x y m) ^ 2 + (r.posAt m l 1 - lpY r x t₀) ^ 2 =
            radAt r x y m ^ 2 ∧
          2 ≤ dist (r.posAt m l) (r.posAt m v) ∧
          (r.posAt m l 1 = lpY r x t₀ ∨ lpY r x t₀ + 3 ≤ r.posAt m l 1)) := by
      intro h1 h2 h3 h4
      rcases le_or_gt (e * (r.posAt m l 0 - cxAt r x y m)) 0 with h | h
      · left
        by_contra hn
        push Not at hn
        nlinarith
      · exact Or.inr ⟨h, h1, hsm, h4⟩
    by_cases hp : l = x ∨ l = y
    · have h1 : r.posAt m l 1 = lpY r x t₀ := by
        rcases hp with rfl | rfl
        · exact hP.2.2.1
        · exact hP.2.2.2.1
      refine circ ?_ h1.ge (by linarith) (Or.inl h1)
      have h2 : (r.posAt m l 0 - cxAt r x y m) ^ 2 = radAt r x y m ^ 2 := by
        unfold cxAt radAt
        rw [div_pow, sq_abs]
        rcases hp with rfl | rfl <;> ring
      rw [h1, h2]; ring
    push Not at hp
    have hcl : ∀ c : Col, c ∈ restFam → (c = cOff ∨ c = cMid) ∨
        (c = cAlign1 ∨ c = cAlign2 ∨ c = cAlign1o) ∨ c ∈ mvFam ∨ c = cVertex ∨ c = cEmove := by
      decide
    rcases hcl _ (hRt.1 l hp.1 hp.2) with h | h | h | h | h
    · exfalso
      rcases hD.1 l h with h | ⟨h, -⟩ <;> linarith
    · exfalso
      have := (hD.2.1 l h).1
      linarith
    · left
      obtain ⟨-, e', he', h1⟩ := hBO l h hhi.le
      have g3 := hdg l hlv h hhi
      rcases al_eq_or he' he with h' | h' <;> rw [h'] at h1 <;> linarith
    · have h1 := (hVL l (by rw [h]; decide)).1
      have h2 := (hVH.1 l (by rw [h]; decide)).1
      refine circ ?_ (by linarith) h1 (Or.inr h2)
      have := hRt.2.2.2 hPF.1 hPF.2 l h
      rw [← this, PhaseCertArrExp.hp_dsq]
    · exact absurd (hEm l h) (dg_pf_not hPF)
  have npv : ∀ v, colAt r m v ∉ pivFam → v ≠ x ∧ v ≠ y := fun v hv =>
    ⟨fun h => hv (h ▸ hP.1), fun h => hv (h ▸ hP.2.1)⟩
  -- no dodger of the band on side `e`
  have hno : ∀ l, colAt r m l ∈ mvFam → lpY r x t₀ - 2 < r.posAt m l 1 →
      ¬ 0 < e * (r.posAt m l 0 - cxAt r x y m) := by
    intro l hl hhi hle
    obtain ⟨hdisc, e', he', h1⟩ := hBO l hl hhi.le
    have hee' : e' = e := by
      rcases al_eq_or he' he with h' | h'
      · exact h'
      · rw [h'] at h1; linarith
    rw [hee'] at h1
    obtain ⟨n1, n2⟩ := npv l (by
      have : ∀ c : Col, c ∈ mvFam → c ∉ pivFam := by decide
      exact this _ hl)
    obtain ⟨e₁, he₁, g1, g2, -⟩ := hDE l hl
    have hs := sight l n1 n2 h1 hhi.le hdisc (fun v hv hvc _ hve => by
      have g3 := g2 v hv hvc
      rw [PhaseCertPostLookMv.pm_sgn_eq he he₁ hle g1] at g3
      exact g3 hve)
    refine hNM _ (al_mem r m j σ l (Or.inr hs)) (PrefreeInv.mv_moving _ hl) ?_
    show 0 < σ * e * (flipX σ (r.posAt m l) 0 - cx (flipO σ (viewAt r m j)))
    rw [hcx, PrefreeSel.fl_side hσ]; exact hle
  intro v hv hve
  by_contra hcon
  push Not at hcon
  obtain ⟨n1, n2⟩ := npv v (by rw [hv]; decide)
  have h1 := (hVL v (by rw [hv]; decide)).1
  have h2 := (hVH.1 v (by rw [hv]; decide)).1
  have hcirc : (r.posAt m v 0 - cxAt r x y m) ^ 2 + (r.posAt m v 1 - lpY r x t₀) ^ 2 =
      radAt r x y m ^ 2 := by
    have := hRt.2.2.2 hPF.1 hPF.2 v hv
    rw [← this, PhaseCertArrExp.hp_dsq]
  have hsq : (e * (r.posAt m v 0 - cxAt r x y m)) ^ 2 = (r.posAt m v 0 - cxAt r x y m) ^ 2 := by
    linear_combination (r.posAt m v 0 - cxAt r x y m) ^ 2 * hee
  have hs := sight v n1 n2 (by
      by_contra hn
      push Not at hn
      nlinarith) (by linarith) hcirc.le (fun l _ hl hhi => hno l hl hhi)
  have harc : (flipX σ (r.posAt m v), colAt r m v) ∈ arcS (flipO σ (viewAt r m j)) (σ * e) := by
    refine Finset.mem_filter.2 ⟨al_mem r m j σ v (Or.inr hs), hv, ?_, ?_⟩
    · rw [hcx, PrefreeSel.fl_side hσ]; exact hve
    · rw [hpY]; show lpY r x t₀ ≤ flipX σ (r.posAt m v) 1
      rw [flip_apply1]; linarith
  have htop : r.posAt m v 1 ≤ topY (flipO σ (viewAt r m j)) (σ * e) := by
    have hle := Finset.le_sup' (fun z : P × Col => z.1 1) harc
    dsimp only at hle
    rw [flip_apply1] at hle
    unfold topY; rw [dite_eq_left ⟨_, harc⟩]
    exact hle.trans (le_max_right _ _)
  have h4 := hFS.2
  rw [hpY, hrad] at h4
  linarith

open PhaseCertArrLook in
/-- **What an aligning output shows** (`PrefreeWindow.selF` on the window). -/
theorem ln_sel {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (m : ℕ)
    (h0 : t₀ ≤ m) (hm : m ≤ t) (i : Fin k) (hom : colAt r m i = cOff ∨ colAt r m i = cMid) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hout : (gRule σ (r.posAt m i) (colAt r m i) (viewAt r m i)).1 = cAlign1 ∨
      (gRule σ (r.posAt m i) (colAt r m i) (viewAt r m i)).1 = cAlign1o) :
    ∃ e, PrefreeSel.SelF r x y t₀ m i e
      (gRule σ (r.posAt m i) (colAt r m i) (viewAt r m i)).1
      (gRule σ (r.posAt m i) (colAt r m i) (viewAt r m i)).2 :=
  PrefreeWindow.selF (W.arr m h0 hm) (W.win m h0 hm) (W.inv m hm) (al_E W m hm) (W.al m h0 hm).2.1
    (W.al m h0 hm).1 (W.al m h0 hm).2.2 i hom _ _ ⟨σ, hσ, rfl, rfl⟩ hout

open PhaseCertArrLook PrefreeGeo in
/-- **Two selections on one line**: the robots stand at least a radius out on opposite sides, and
both outputs are `align1` (each lands on its own side). -/
theorem ln_two {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t)
    (j1 j2 : Fin k) (hne : j1 ≠ j2) (s₁ s₂ : ℕ) (h01 : t₀ ≤ s₁) (hs₁ : s₁ ≤ t) (h02 : t₀ ≤ s₂)
    (hs₂ : s₂ ≤ t) (om2 : colAt r s₂ j2 = cOff ∨ colAt r s₂ j2 = cMid) {e1 e2 : ℝ} {c1 c2 : Col}
    {z1 z2 : P} (S1 : PrefreeSel.SelF r x y t₀ s₁ j1 e1 c1 z1)
    (S2 : PrefreeSel.SelF r x y t₀ s₂ j2 e2 c2 z2) (hact : PrefreeSel.Act r t₀ s₂ j1)
    (hg : r.posAt s₁ j1 1 = r.posAt s₂ j2 1)
    (hp12 : r.posAt s₂ j1 = r.posAt s₁ j1) (hp21 : r.posAt s₁ j2 = r.posAt s₂ j2)
    (c R : ℝ) (hc1 : cxAt r x y s₁ = c) (hc2 : cxAt r x y s₂ = c) (hr2 : radAt r x y s₂ = R) :
    c1 = cAlign1 ∧ c2 = cAlign1 ∧ ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ R ≤ e * (r.posAt s₁ j1 0 - c) ∧
        R ≤ -e * (r.posAt s₂ j2 0 - c) := by
  have hR := al_rad W s₂ h02 hs₂
  obtain ⟨-, g1, g2⟩ := al_two W s₂ h02 hs₂ j2 j1 hne om2 S2 hact
  rw [hr2] at hR g1 g2
  rw [hc2] at g1 g2
  rw [hp12] at g2
  have own : ∀ {e : ℝ} {c' : Col} {Q z : P}, PrefreeSel.LandOK Q c e c' z → R ≤ e * (Q 0 - c) →
      c' = cAlign1 := by
    rintro e c' Q z ⟨-, h1, ⟨h, -⟩ | ⟨-, h⟩⟩ h2
    · exact h
    · exfalso; linarith
  have he1 : e1 = -e2 := by
    rcases S1.s2 j2 hne.symm (by rw [hp21]; exact hg.symm) with h | ⟨-, -, h | h⟩
    · rw [hc1] at h; rw [h, mul_zero] at g2; exfalso; linarith
    · rw [hc1] at h
      exact PrefreeStep.same_side S1.he (by rcases S2.he with h | h <;> rw [h] <;> norm_num) h
        (by linarith)
    · rw [hc1, hp21] at h
      refine PrefreeStep.opp_side S2.he S1.he (a := r.posAt s₂ j2 0 - c) (by linarith) h
  have l1 := S1.land
  have l2 := S2.land
  rw [hc1] at l1
  rw [hc2] at l2
  refine ⟨own l1 (by rw [he1]; exact g2), own l2 g1, -e2, ?_, g2, by rw [neg_neg]; exact g1⟩
  rcases S2.he with h | h <;> rw [h] <;> norm_num

open PhaseCertArrLook in
/-- At a selecting *Look* of `j` no robot is in the band just above `j` (sight hypothesis of
`al_line`). -/
theorem eq_hno {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (m : ℕ)
    (h0 : t₀ ≤ m) (hm : m ≤ t) (j : Fin k) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hT : TwoPiv (flipO σ (viewAt r m j)))
    (hsec : flipX σ (r.posAt m j) 1 = secY (flipO σ (viewAt r m j)))
    (hom : colAt r m j = cOff ∨ colAt r m j = cMid) :
    ∀ l, r.posAt m l 1 ≤ r.posAt m j 1 ∨ r.posAt m j 1 + 2 < r.posAt m l 1 := by
  have hD := (W.arr m h0 hm).2.2.2.2.1.1 j hom
  have hj : r.posAt m j 1 + 5 < lpY r x t₀ := by rcases hD with h | ⟨h, -⟩ <;> linarith
  intro l
  rcases al_low W m h0 hm j hσ hT hsec l with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- **One-dimensional gap** (C2 equal level, step (4)): two segments, the first with `s • x ≤ M₁` at both ends, the second with `M₂ ≤ s • x` at both
ends, and `M₁ + 2 < M₂`, are more than `2` apart at every pair of points. -/
theorem eq_gap1d {a b c e z q : P} {s M₁ M₂ : ℝ} (hs : s = 1 ∨ s = -1)
    (h1a : s * a 0 ≤ M₁) (h1b : s * b 0 ≤ M₁) (h2c : M₂ ≤ s * c 0) (h2e : M₂ ≤ s * e 0)
    (hgap : M₁ + 2 < M₂) (hz : z ∈ segment ℝ a b) (hq : q ∈ segment ℝ c e) :
    2 < dist z q := by
  have hz1 : -M₁ ≤ (-s) * (z 0 - 0) :=
    fl_seg (e := -s) (c := 0) (B := -M₁) (by linarith) (by linarith) hz
  have hq1 : M₂ ≤ s * (q 0 - 0) := fl_seg (e := s) (c := 0) (B := M₂) (by linarith) (by linarith) hq
  have hx := pc_abs_x z q
  have hsq : s * (q 0 - z 0) > 2 := by nlinarith
  have habs : 2 < |z 0 - q 0| := by
    rcases hs with rfl | rfl
    · rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  linarith

/-- The reservation form of a strict gap. -/
theorem eq_gap_form {z q Z Q : P} (h : 2 < dist z q) :
    2 ≤ dist z q ∧ ((z = Z ∧ q = Q) ∨ 2 < dist z q) := ⟨h.le, Or.inr h⟩

/-- **The half-window path of an aligner stays out on its side** (C2, opposite sides): from an
abscissa `x` at least `R / 2` out on side `s` to the half-window point `(x_p + c) / 2` of the pivot
`p` of side `s` (`s (x_p - c) = R`), every point is at least `R / 2` out on side `s`. -/
theorem eq_half_side {x c xp R s h : ℝ} {z : P} (hp : s * (xp - c) = R) (hx : R / 2 ≤ s * (x - c))
    (hz : z ∈ segment ℝ (!₂[x, h] : P) !₂[(xp + c) / 2, h]) : R / 2 ≤ s * (z 0 - c) := by
  refine fl_seg (by simpa using hx) ?_ hz
  simp only [Matrix.cons_val_zero]
  linarith

/-- **Opposite sides** (C2 equal level, case (c)): two half-window paths (any heights), out on
the opposite sides `s` and `-s` by at least `R / 2 > 1`, are more than `2` apart. -/
theorem eq_opp_clear {x x' c xp xq R s h h' : ℝ} {z q : P} (hs : s = 1 ∨ s = -1) (hR : 2 < R)
    (hp : s * (xp - c) = R) (hx : R / 2 ≤ s * (x - c))
    (hq' : -s * (xq - c) = R) (hx' : R / 2 ≤ -s * (x' - c))
    (hz : z ∈ segment ℝ (!₂[x, h] : P) !₂[(xp + c) / 2, h])
    (hq : q ∈ segment ℝ (!₂[x', h'] : P) !₂[(xq + c) / 2, h']) : 2 < dist z q := by
  have h1 := eq_half_side hp hx hz
  have h2 := eq_half_side hq' hx' hq
  have hd := pc_abs_x z q
  have : 2 < |z 0 - q 0| := by
    rcases hs with rfl | rfl
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
  linarith


/-- The landing point of the upward step chosen at the selecting *Look* `s₀` (global). -/
noncomputable def eTgt {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (σ : ℝ) (s₀ : ℕ) (j : Fin k) : P :=
  flipX σ (upDest (flipX σ (r.posAt s₀ j)) (flipO σ (viewAt r s₀ j))
    (alignSide (flipX σ (r.posAt s₀ j)) (flipO σ (viewAt r s₀ j))) 3)

/-- **The record of an executed selection** at `u`, with its selecting *Look* `s₀`. -/
structure ERec {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (t₀ : ℕ) (j : Fin k) (s₀ u : ℕ) (σ : ℝ) : Prop where
  h0 : t₀ ≤ s₀
  hlt : s₀ < u
  look : r.ev s₀ = .look j
  idle : (r.state s₀).phase j = .idle
  om : colAt r s₀ j = cOff ∨ colAt r s₀ j = cMid
  hσ : σ = 1 ∨ σ = -1
  two : TwoPiv (flipO σ (viewAt r s₀ j))
  low : flipX σ (r.posAt s₀ j) 1 < pY (flipO σ (viewAt r s₀ j))
  sec : flipX σ (r.posAt s₀ j) 1 = secY (flipO σ (viewAt r s₀ j))
  sel : AlignSel (flipX σ (r.posAt s₀ j)) (flipO σ (viewAt r s₀ j))
  out : colAt r (u + 1) j = cAlign1 ∨ colAt r (u + 1) j = cAlign1o
  rule : bRule (flipX σ (r.posAt s₀ j)) (colAt r s₀ j) (flipO σ (viewAt r s₀ j)) =
    (colAt r (u + 1) j, upDest (flipX σ (r.posAt s₀ j)) (flipO σ (viewAt r s₀ j))
      (alignSide (flipX σ (r.posAt s₀ j)) (flipO σ (viewAt r s₀ j))) 3)
  mv : (r.state (u + 1)).phase j = .moving (eTgt r σ s₀ j)
  pos1 : r.posAt (u + 1) j = r.posAt s₀ j
  still : ∀ w, s₀ ≤ w → w ≤ u → r.posAt w j = r.posAt s₀ j
  pf : ∀ w, s₀ < w → w ≤ u → PhaseCertArrLook.AlPF r x y w
  high : r.posAt s₀ j 1 + 8 < lpY r x t₀
  act : ∀ w, s₀ < w → w ≤ u → PrefreeSel.Act r t₀ w j

open PhaseCertArrLook PrefreeGeo in
/-- **The record exists** for every executed selection in `[t₀, t]`. -/
theorem eq_rec_le {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (j : Fin k)
    (u : ℕ) (h0 : t₀ ≤ u) (hut : u ≤ t) (hu : SelExec r j u) :
    ∃ s₀ σ, ERec r x y t₀ j s₀ u σ := by
  obtain ⟨hev, hom, hout1⟩ := hu
  rcases al_rstep inst r d W.adm u j with ⟨-, hc, -⟩ | ⟨he, -⟩ | ⟨-, a', cf, hph, hpos, hp1, hc1, σ, hσ, hcol, hmv⟩ |
      ⟨y', q, he, -⟩ | ⟨y', he, -⟩
  · exfalso; rw [hc] at hout1
    rcases hom with h | h <;> rcases hout1 with h' | h' <;> rw [h] at h' <;> exact absurd h' (by decide)
  · rw [hev] at he; cases he
  swap
  · rw [hev] at he; cases he
  swap
  · rw [hev] at he; cases he
  have hout : (gRule σ (cf j).1 (cf j).2 (gviewF cf j)).1 ∈
      ({cAlign1, cMv1, cAlign1o} : Finset Col) := by
    rw [← hcol]; rcases hout1 with h | h <;> rw [h] <;> decide
  obtain ⟨-, -, -, -, -, hAH, -⟩ := W.win u h0 hut
  obtain ⟨m, h1, h2, hevm, hid, hcf, hnc', hhi, hal⟩ := hAH.2 j a' cf hph hom ⟨σ, hσ, hout⟩
  have hsince := al_since inst r d W.adm j m hevm hid u hnc'
  obtain ⟨-, hpl, hcl⟩ := hsince u h2 le_rfl
  have hcm : colAt r m j = cOff ∨ colAt r m j = cMid := by rw [← hcl]; exact hom
  have hO : gviewF cf j = viewAt r m j := by rw [hcf]; rfl
  have hp1' : (cf j).1 = r.posAt m j := by rw [hp1, hpl]
  have hc1' : (cf j).2 = colAt r m j := by rw [hc1, hcl]
  have hg : gRule σ (cf j).1 (cf j).2 (gviewF cf j) =
      gRule σ (r.posAt m j) (colAt r m j) (viewAt r m j) := by rw [hp1', hc1', hO]
  rw [hg] at hcol hmv hout
  have hnc : (bRule (flipX σ (r.posAt m j)) (colAt r m j) (flipO σ (viewAt r m j))).1 ∈
      dodgeFam := by
    have : (gRule σ (r.posAt m j) (colAt r m j) (viewAt r m j)).1 =
        (bRule (flipX σ (r.posAt m j)) (colAt r m j) (flipO σ (viewAt r m j))).1 := by
      rw [gRule_eq]
    rw [← this]; rw [← hcol]; rcases hout1 with h | h <;> rw [h] <;> decide
  obtain ⟨hT, hlow, hsec, hsel⟩ := al_off _ _ _ hcm hnc
  have hcolb : colAt r (u + 1) j =
      (bRule (flipX σ (r.posAt m j)) (colAt r m j) (flipO σ (viewAt r m j))).1 := by
    rw [hcol, gRule_eq]
  rcases hsel with ⟨-, hb⟩ | ⟨hS, -, hb⟩
  · exfalso; rw [hb] at hcolb
    have hm1 : colAt r (u + 1) j = cMv1 := hcolb
    rcases hout1 with h | h <;> rw [h] at hm1 <;> exact absurd hm1 (by decide)
  have hrule : bRule (flipX σ (r.posAt m j)) (colAt r m j) (flipO σ (viewAt r m j)) =
      (colAt r (u + 1) j, upDest (flipX σ (r.posAt m j)) (flipO σ (viewAt r m j))
        (alignSide (flipX σ (r.posAt m j)) (flipO σ (viewAt r m j))) 3) := by
    rcases hb with hb | hb <;> rw [hcolb, hb]
  have hPF : ∀ w, m < w → w ≤ u → AlPF r x y w := by
    intro w hw hwu
    refine al_pf_of (al_piv W w (by omega) (by omega)) fun hx => ?_
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hEN, -⟩ := W.win w (by omega) (by omega)
    obtain ⟨g1, -, g3⟩ := hsince w hw hwu
    have := (hEN hx j).2 _ _ g1 (by rw [g3]; exact hcm) σ hσ
    apply this
    have e2 : gRule σ ((r.state m).seen j).1 ((r.state m).seen j).2 (gviewF (r.state m).seen j) =
        gRule σ (r.posAt m j) (colAt r m j) (viewAt r m j) := by
      rw [PhaseCertArrExp.gview_seen, PhaseCertArrExp.seen_eq]
    rw [e2]; exact hout
  have hx0 : colAt r t₀ x = cPivot := (W.arr t₀ le_rfl (h0.trans hut)).1.1.2.1
  have hgo : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (gRule σ (cf j).1 (cf j).2 (gviewF cf j)).1 ∈ ({cAlign1, cAlign1o} : Finset Col) := by
    refine ⟨σ, hσ, ?_⟩
    rw [hg, ← hcol]; rcases hout1 with h | h <;> rw [h] <;> decide
  obtain ⟨-, hhigh⟩ := hal hgo
  refine ⟨m, σ, ⟨h1, h2, hevm, hid, hcm, hσ, hT, hlow, hsec, hS, hout1, hrule, ?_, ?_, ?_, hPF, ?_,
    ?_⟩⟩
  · rw [hmv, gRule_eq, hrule]; rfl
  · rw [hpos, hpl]
  · intro w hw hwu
    rcases eq_or_lt_of_le hw with rfl | hw'
    · rfl
    · exact (hsince w hw' hwu).2.1
  · have := hhigh x hx0; unfold lpY; exact this
  · intro w hw hwu
    obtain ⟨g1, -, g3⟩ := hsince w hw hwu
    refine Or.inl ⟨(by rw [g3]; exact hcm : colAt r w j = cOff ∨ colAt r w j = cMid), _, _, ⟨_, _, σ, g1, hσ, rfl, rfl⟩, ?_⟩
    have e2 : gRule σ ((r.state m).seen j).1 ((r.state m).seen j).2 (gviewF (r.state m).seen j) =
        gRule σ (r.posAt m j) (colAt r m j) (viewAt r m j) := by
      rw [PhaseCertArrExp.gview_seen, PhaseCertArrExp.seen_eq]
    rw [e2, ← hcol]; exact hout1

/-- `eq_rec_le` for a selection executed before `t`. -/
theorem eq_rec {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : PhaseCertArrLook.AlW inst r d x y t₀ t)
    (j : Fin k) (u : ℕ) (h0 : t₀ ≤ u) (hut : u < t) (hu : SelExec r j u) :
    ∃ s₀ σ, ERec r x y t₀ j s₀ u σ := eq_rec_le W j u h0 hut.le hu

/-- An `align1`/`align1o` robot whose *Compute* keeps its colour stays in place. -/
theorem eq_stay {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (c : Col) (hc : c = cAlign1 ∨ c = cAlign1o)
    (O : Finset (P × Col)) (h : (gRule σ p c O).1 = c) : (gRule σ p c O).2 = p := by
  rw [gRule_eq] at h
  dsimp only at h
  rcases PhaseCertArrDodge.dg_al1 (flipX σ p) c hc (flipO σ O) with ⟨-, hb⟩ | hb
  · rw [hb] at h; dsimp only at h
    rcases hc with rfl | rfl <;> exact absurd h (by decide)
  · exact fl_gfix hσ p c O (by rw [hb])

/-- **Colour persistence** after the last executed selection: an `align1`/`align1o` robot at `t`
has shown that colour since its last executed selection `u`. -/
theorem eq_persist {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) {t₀ t : ℕ} (j : Fin k)
    (u : ℕ) (hu : SelRecE r t₀ t j u) (hc : colAt r t j = cAlign1 ∨ colAt r t j = cAlign1o) :
    ∀ v, u < v → v ≤ t → colAt r v j = colAt r t j := by
  have key : ∀ n v, v + n = t → u < v → colAt r v j = colAt r t j := by
    intro n
    induction n with
    | zero => intro v hv _; rw [← hv]; rfl
    | succ n ih =>
      intro v hv huv
      have h1 := ih (v + 1) (by omega) (by omega)
      have hca : colAt r (v + 1) j = cAlign1 ∨ colAt r (v + 1) j = cAlign1o := by rw [h1]; exact hc
      rw [← h1]
      rcases PhaseCertArrStepWinOff.wo_col inst r d hadm v j with h | ⟨a, cf, σ, hev, -, hσ, -, hc2, -, hb, hg⟩
      · exact h.symm
      · have hsrc := PhaseCertArrStepWinOff.sh_al_src (σ := σ) (cf j).1 (cf j).2 (gviewF cf j)
          (by rw [← hg]; rcases hca with h | h <;> simp [h])
        rw [hc2] at hsrc
        rcases hsrc with (h | h | h) | ⟨hom, hout⟩
        · rcases PhaseCertArrDodge.dg_al1 (flipX σ (cf j).1) (cf j).2 (by rw [hc2]; exact Or.inl h)
            (flipO σ (gviewF cf j)) with ⟨-, hb2⟩ | hb2
          · exfalso; rw [hb2] at hb
            have : colAt r (v + 1) j = cAlign2 := hb
            rcases hca with h' | h' <;> rw [h'] at this <;> exact absurd this (by decide)
          · rw [hb2] at hb; rw [hb, hc2]
        · rcases PhaseCertArrDodge.dg_al1 (flipX σ (cf j).1) (cf j).2 (by rw [hc2]; exact Or.inr h)
            (flipO σ (gviewF cf j)) with ⟨-, hb2⟩ | hb2
          · exfalso; rw [hb2] at hb
            have : colAt r (v + 1) j = cAlign2 := hb
            rcases hca with h' | h' <;> rw [h'] at this <;> exact absurd this (by decide)
          · rw [hb2] at hb; rw [hb, hc2]
        · exfalso
          rw [hc2, h, PhaseCertArrStepWinOff.sh_al2] at hb
          have : colAt r (v + 1) j = cOff := hb
          rcases hca with h' | h' <;> rw [h'] at this <;> exact absurd this (by decide)
        · exfalso
          refine hu.2.2.2 v huv (by omega) ⟨hev, hom, ?_⟩
          rw [hg, hc2]; exact hout
  intro v huv hvt
  exact key (t - v) v (by omega) huv

/-- **The path of an aligner** after its last executed selection `u` while its colour is kept: it
is on the segment from its point to the landing point `T`, its pending target is `T`, and when it
is not moving it stands at `T`. -/
theorem eq_path {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (j : Fin k) (u N : ℕ)
    (c0 : Col) (hc0 : c0 = cAlign1 ∨ c0 = cAlign1o) (T : P)
    (hph : (r.state (u + 1)).phase j = .moving T)
    (hcol : ∀ v, u < v → v ≤ N → colAt r v j = c0) :
    ∀ v, u + 1 ≤ v → v ≤ N → r.posAt v j ∈ segment ℝ (r.posAt (u + 1) j) T ∧
      (∀ z : P, (r.state v).phase j = .moving z → z = T) ∧
      ((∀ z : P, (r.state v).phase j ≠ .moving z) → r.posAt v j = T) := by
  intro v hv
  induction v, hv using Nat.le_induction with
  | base =>
    intro _
    refine ⟨left_mem_segment ℝ _ _, fun z hz => ?_, fun h => absurd hph (h T)⟩
    rw [hph] at hz; cases hz; rfl
  | succ v hv ih =>
    intro hvN
    obtain ⟨hs, hm, hn⟩ := ih (by omega)
    rcases PhaseCertArrLook.al_rstep inst r d hadm v j with ⟨hp, -, hph'⟩ |
        ⟨-, hid, hp, -, hph'⟩ | ⟨-, a, cf, hlk, hp, hp1, hc1, σ, hσ, hcn, hph'⟩ |
        ⟨y', q, -, hmy, hseg, -, hph'⟩ | ⟨y', -, hmy, hp, -, hph'⟩
    · rw [hp, hph']; exact ⟨hs, hm, hn⟩
    · have hT : r.posAt v j = T := hn (fun z hz => by rw [hid] at hz; cases hz)
      rw [hp, hph']
      exact ⟨hs, (fun z hz => by cases hz), fun _ => hT⟩
    · have hT : r.posAt v j = T := hn (fun z hz => by rw [hlk] at hz; cases hz)
      have hcv : colAt r v j = c0 := hcol v (by omega) (by omega)
      have hcv1 : colAt r (v + 1) j = c0 := hcol (v + 1) (by omega) hvN
      have e : (cf j).2 = c0 := hc1.trans hcv
      have hcn' := hcn
      rw [hcv1, e] at hcn'
      have hst := eq_stay hσ (cf j).1 c0 hc0 (gviewF cf j) hcn'.symm
      rw [e] at hph'
      rw [hp, hph']
      refine ⟨hs, fun z hz => ?_, fun h => hT⟩
      cases hz
      rw [hst, hp1, hT]
    · have hy := hm y' hmy
      subst hy
      rw [hph']
      refine ⟨(convex_segment _ _).segment_subset hs (right_mem_segment ℝ _ _) hseg,
        fun z hz => by cases hz; rfl, fun h => absurd rfl (h y')⟩
    · have hy := hm y' hmy
      subst hy
      rw [hp, hph']
      exact ⟨right_mem_segment ℝ _ _, (fun z hz => by cases hz), fun _ => rfl⟩

open PhaseCertArrLook in
/-- **A selector has stood at its point since `t₀`**: a robot that left `off`/`mid` and landed does
not select again (`PrefreeStep.sel_never`). -/
theorem eq_hold {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (m : ℕ)
    (h0 : t₀ ≤ m) (hm : m ≤ t) (j : Fin k) (hom : colAt r m j = cOff ∨ colAt r m j = cMid)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hout : (gRule σ (r.posAt m j) (colAt r m j) (viewAt r m j)).1 = cAlign1 ∨
      (gRule σ (r.posAt m j) (colAt r m j) (viewAt r m j)).1 = cAlign1o) :
    ∀ s, t₀ ≤ s → s ≤ m → r.posAt s j = r.posAt m j := by
  obtain ⟨e, S⟩ := ln_sel W m h0 hm j hom σ hσ hout
  exact fun s h1 h2 => (al_never W m h0 hm j hom S s h1 h2).2

/-- The landing point is `3` higher and less than `5/4` aside. -/
theorem eq_tgt_xy {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (s₀ : ℕ) (j : Fin k) :
    eTgt r σ s₀ j 1 = r.posAt s₀ j 1 + 3 ∧ |eTgt r σ s₀ j 0 - r.posAt s₀ j 0| ≤ 5 / 4 := by
  unfold eTgt
  refine ⟨?_, ?_⟩
  · rw [flip_apply1, PrefreeGeo.al_up1, flip_apply1]
  · have hA := PrefreeGeo.al_align_pm (flipX σ (r.posAt s₀ j)) (flipO σ (viewAt r s₀ j))
    obtain ⟨u1, u2⟩ := PrefreeGeo.al_up (flipX σ (r.posAt s₀ j)) (flipO σ (viewAt r s₀ j)) _ hA
    rw [flip_apply0] at u1 u2 ⊢
    exact PrefreeGeo.al_shift hσ hA u1 u2

open PhaseCertArrLook in
/-- **The earlier selector is still at its point** at the later selecting *Look* `s₂` of a
line-mate `j2`: holding its snapshot, or on its upward path but not above line `g` (`al_low`). -/
theorem eq_early {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t)
    (j1 j2 : Fin k) (s₁ u1 s₂ u2 : ℕ) (σ1 σ2 : ℝ) (R1 : ERec r x y t₀ j1 s₁ u1 σ1)
    (R2 : ERec r x y t₀ j2 s₂ u2 σ2) (hs₂ : s₂ ≤ t) (hs : s₁ < s₂)
    (hg : r.posAt s₁ j1 1 = r.posAt s₂ j2 1)
    (hpath : ∀ w, u1 + 1 ≤ w → w ≤ t →
      r.posAt w j1 ∈ segment ℝ (r.posAt (u1 + 1) j1) (eTgt r σ1 s₁ j1)) :
    r.posAt s₂ j1 = r.posAt s₁ j1 := by
  rcases le_or_gt s₂ u1 with h | h
  · exact R1.still s₂ hs.le h
  have hseg := hpath s₂ (by omega) hs₂
  rw [R1.pos1] at hseg
  obtain ⟨τ, hτ0, hτ1, hτ⟩ := PhaseCertArrExp.seg_coord hseg
  have hT := (eq_tgt_xy r R1.hσ s₁ j1).1
  have h1 := hτ 1
  rw [hT] at h1
  rcases al_low W s₂ (R2.h0) hs₂ j2 R2.hσ R2.two R2.sec j1 with hl | hl
  · have hτz : τ = 0 := by
      have : r.posAt s₂ j1 1 ≤ r.posAt s₁ j1 1 := by rw [hg]; exact hl
      nlinarith
    apply point_ext
    · rw [hτ 0, hτz]; ring
    · rw [h1, hτz]; ring
  · exfalso
    have := R1.high
    nlinarith

/-- Centre and radius are constant once both pivots show `pivot`/`free` throughout. -/
theorem eq_cxc {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (m N : ℕ)
    (hPF : ∀ w, m < w → w ≤ N → PhaseCertArrLook.AlPF r x y w) :
    ∀ s, m ≤ s → s ≤ N → cxAt r x y s = cxAt r x y N ∧ radAt r x y s = radAt r x y N := by
  intro s h1 h2
  obtain ⟨a1, b1⟩ := PhaseCertArrLook.al_static inst r d hadm x y m s h1
    (fun w hw hws => hPF w hw (hws.trans h2))
  obtain ⟨a2, b2⟩ := PhaseCertArrLook.al_static inst r d hadm x y m N (h1.trans h2) hPF
  exact PhaseCertArrLook.al_cx r x y (a1.trans a2.symm) (b1.trans b2.symm)

/-- The pivot named by an `align1` side clause is on the robot's side, a radius away. -/
theorem eq_side_R {x0 c xp R e : ℝ} (he : e = 1 ∨ e = -1) (hR : 0 ≤ R) (hx : 0 < e * (x0 - c))
    (hp : (xp - c) ^ 2 = R ^ 2) (hs : AlSideAt x0 c cAlign1 xp) : e * (xp - c) = R := by
  have he2 : e * e = 1 := sq_sigma he
  rcases hs with h | ⟨h, -⟩ | ⟨-, h⟩
  · rw [h, sub_self, mul_zero] at hx; exact absurd hx (lt_irrefl _)
  · exact absurd h (by decide)
  · have hpos : 0 < e * (xp - c) := by
      have : 0 < (e * (xp - c)) * (e * (x0 - c)) := by
        have : (e * (xp - c)) * (e * (x0 - c)) = (e * e) * ((xp - c) * (x0 - c)) := by ring
        rw [this, he2, one_mul]; exact h
      exact pos_of_mul_pos_left this hx.le
    have hsq : (e * (xp - c)) ^ 2 = R ^ 2 := by
      have : (e * (xp - c)) ^ 2 = (e * e) * (xp - c) ^ 2 := by ring
      rw [this, he2, one_mul, hp]
    nlinarith [sq_nonneg (e * (xp - c) - R), sq_nonneg (e * (xp - c) + R)]

/-- Two points out on opposite sides by at least `R / 2 > 1` are more than `2` apart. -/
theorem eq_sep2 {z q : P} {e c R : ℝ} (he : e = 1 ∨ e = -1) (hR : 4 < R)
    (hz : R / 2 ≤ e * (z 0 - c)) (hq : R / 2 ≤ -e * (q 0 - c)) : 2 < dist z q := by
  have hd := pc_abs_x z q
  have : 2 < |z 0 - q 0| := by
    rcases he with rfl | rfl
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
  linarith

open PhaseCertArrLook in
/-- The selection behind a record (`SelF`). -/
theorem er_sel {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) {j : Fin k}
    {s u : ℕ} {σ : ℝ} (R : ERec r x y t₀ j s u σ) (hs : s ≤ t) :
    ∃ e z, PrefreeSel.SelF r x y t₀ s j e (colAt r (u + 1) j) z := by
  have h : (gRule σ (r.posAt s j) (colAt r s j) (viewAt r s j)).1 = colAt r (u + 1) j := by
    rw [gRule_eq]; exact congrArg Prod.fst R.rule
  obtain ⟨e, S⟩ := ln_sel W s R.h0 hs j R.om σ R.hσ (by rw [h]; exact R.out)
  rw [h] at S
  exact ⟨e, _, S⟩

open PhaseCertArrLook in
/-- A robot of a record is selected and not placed while it shows a waiting colour. -/
theorem er_act {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {x y : Fin k}
    {t₀ : ℕ} {j : Fin k} {s u : ℕ} {σ : ℝ} (R : ERec r x y t₀ j s u σ) (w : ℕ) (hw : s < w)
    (hc : u < w → colAt r w j ∈ waitingCol) : PrefreeSel.Act r t₀ w j := by
  rcases le_or_gt w u with h | h
  · exact R.act w hw h
  have hcl : ∀ c : Col, c ∈ waitingCol → (c = cOff ∨ c = cMid) ∨
      ((c = cAlign1 ∨ c = cAlign1o) ∨ c = cAlign2) := by decide
  rcases hcl _ (hc h) with h' | h'
  · refine Or.inr (Or.inr ⟨h', fun hN => ?_⟩)
    have := hN (u + 1) (by have := R.h0; have := R.hlt; omega) h
    rcases R.out with g | g <;> rw [g] at this <;> exact absurd this (by decide)
  · exact Or.inr (Or.inl h')

open PhaseCertArrLook in
/-- **Two selections at one level** (C2 equal level): the two robots are at least a radius out on
opposite sides, and both outputs are `align1` (`ln_two`). -/
theorem eq_pair {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t)
    (j1 j2 : Fin k) (hne : j1 ≠ j2) (s₁ u1 s₂ u2 : ℕ) (σ1 σ2 : ℝ)
    (R1 : ERec r x y t₀ j1 s₁ u1 σ1) (R2 : ERec r x y t₀ j2 s₂ u2 σ2) (hs₂ : s₂ ≤ t)
    (hs : s₁ < s₂) (hw : u1 < s₂ → colAt r s₂ j1 ∈ waitingCol)
    (hg : r.posAt s₁ j1 1 = r.posAt s₂ j2 1)
    (hp12 : r.posAt s₂ j1 = r.posAt s₁ j1) (c R : ℝ) (hc1 : cxAt r x y s₁ = c)
    (hc2 : cxAt r x y s₂ = c) (hr2 : radAt r x y s₂ = R) :
    colAt r (u1 + 1) j1 = cAlign1 ∧ colAt r (u2 + 1) j2 = cAlign1 ∧
      ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ R ≤ e * (r.posAt s₁ j1 0 - c) ∧
        R ≤ -e * (r.posAt s₂ j2 0 - c) := by
  obtain ⟨e1, z1, S1⟩ := er_sel W R1 (by omega)
  obtain ⟨e2, z2, S2⟩ := er_sel W R2 hs₂
  have hp21 := eq_hold W s₂ R2.h0 hs₂ j2 R2.om σ2 R2.hσ (by
    rw [gRule_eq, R2.rule]; exact R2.out) s₁ R1.h0 hs.le
  exact ln_two W j1 j2 hne s₁ s₂ R1.h0 (by omega) R2.h0 hs₂ R2.om S1 S2 (er_act R1 s₂ hs hw) hg
    hp12 hp21 c R hc1 hc2 hr2

open PhaseCertArrLook in
/-- Room at a later time is room at an earlier one, without an expansion between. -/
theorem ln_low_back {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (s : ℕ)
    (h0 : t₀ ≤ s) (e : ℝ) : ∀ m, s ≤ m → m ≤ t → (∀ w, s ≤ w → w ≤ m → PrefreeSel.PF r x y w) →
      PrefreeSel.Low r x y t₀ m e → PrefreeSel.Low r x y t₀ s e := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact fun _ _ h => h
  | succ m hm ih =>
    intro hmt hPF hL
    have inv := PrefreeWindow.al_window_inv inst r d W.adm x y t₀ t W.arr W.win W.inv
      (fun u hu => W.ent u (by omega))
    obtain ⟨-, F, -, HI, -⟩ := inv m (by omega) (by omega)
    obtain ⟨-, F1, -, -⟩ := inv (m + 1) (by omega) hmt
    have H : PrefreeSel.Cx inst r d x y t₀ m :=
      ⟨by omega, W.adm, fun v a b => W.arr v a (by omega), fun v a b => W.win v a (by omega),
        (W.win (m + 1) (by omega) (by omega)).2.2.2.2.2.2.2.2.1,
        (W.win (m + 1) (by omega) (by omega)).1, W.inv m (by omega), fun u hu => W.ent u (by omega), F, F1, HI⟩
    exact ih (by omega) (fun w a b => hPF w a (by omega))
      (PrefreeStep.low_bw H (hPF m hm (by omega)) (hPF (m + 1) (by omega) le_rfl) hL)

open PhaseCertArrLook in
/-- **A held selection**: while a robot holds the snapshot of its selecting *Look* it counts as a
dodger or as a selected aligner, and no pivot shows an expansion colour. -/
theorem ln_held {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (l : Fin k)
    (m s : ℕ) (h0 : t₀ ≤ m) (hs : s ≤ t) (hev : r.ev m = .look l)
    (hid : (r.state m).phase l = .idle) (hnc : ∀ v, m < v → v < s → r.ev v ≠ .compute l) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hom : colAt r m l = cOff ∨ colAt r m l = cMid)
    (hout : (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).1 ∈
      ({cAlign1, cMv1, cAlign1o} : Finset Col)) : ∀ w, m < w → w ≤ s →
    ((gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).1 = cMv1 → PrefreeInv.Dodger r w l) ∧
    (((gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).1 = cAlign1 ∨
      (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).1 = cAlign1o) →
        PrefreeSel.Act r t₀ w l) ∧ AlPF r x y w := by
  intro w h1 h2
  obtain ⟨g1, -, g3⟩ := al_since inst r d W.adm l m hev hid s hnc w h1 h2
  have omw : colAt r w l = cOff ∨ colAt r w l = cMid := by rw [g3]; exact hom
  have e2 : gRule σ ((r.state m).seen l).1 ((r.state m).seen l).2 (gviewF (r.state m).seen l) =
      gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l) := by
    rw [PhaseCertArrExp.gview_seen, PhaseCertArrExp.seen_eq]
  refine ⟨fun h => Or.inr ⟨_, _, g1, omw, σ, hσ, by rw [e2]; exact h⟩,
    fun h => Or.inl ⟨omw, _, _, ⟨_, _, σ, g1, hσ, rfl, rfl⟩, by rw [e2]; exact h⟩, ?_⟩
  refine al_pf_of (al_piv W w (by omega) (by omega)) fun hx => ?_
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hEN, -⟩ := W.win w (by omega) (by omega)
  exact (hEN hx l).2 _ _ g1 omw σ hσ (by rw [e2]; exact hout)

open PhaseCertArrLook PhaseCertArrDodge in
/-- **No later dodge from the line of a selector**: the side of a dodging robot has room
(`ln_room`), so at an earlier selecting *Look* it stood in a half window with room, which
excludes the selection. -/
theorem ln_dodge_lt {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (l j : Fin k)
    (hjl : j ≠ l) (s m : ℕ) (h0 : t₀ ≤ s) (hsm : s < m) (hm : m ≤ t) {e : ℝ} {c : Col} {z : P}
    (S : PrefreeSel.SelF r x y t₀ s l e c z) (hom : colAt r m j = cOff ∨ colAt r m j = cMid) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hout : (gRule σ (r.posAt m j) (colAt r m j) (viewAt r m j)).1 = cMv1)
    (hpos : r.posAt s j = r.posAt m j) (hy : r.posAt s j 1 = r.posAt s l 1)
    (hPF : ∀ w, s < w → w ≤ m → AlPF r x y w) : False := by
  obtain ⟨-, -, e', he', h1, h2, -⟩ := PrefreeSel.mv1F (W.arr m (by omega) hm) (W.inv m hm)
    (al_E W m hm) j hom _ ⟨σ, hσ, hout.symm, rfl⟩
  have hL := ln_room W m (by omega) hm j hom σ hσ hout e' he' h1
  have hL' := ln_low_back W s h0 e' m hsm.le hm (fun w a b => by
    rcases eq_or_lt_of_le a with rfl | a
    · exact S.pf
    · have := dg_pf_not (hPF w a b)
      exact ⟨fun h => this (Or.inl h), fun h => this (Or.inr h)⟩) hL
  obtain ⟨hcx, hrd⟩ := eq_cxc inst r d W.adm x y s m hPF s le_rfl hsm.le
  refine S.s1 j hjl hy e' he' hL' ?_
  rw [hcx, hrd, hpos]
  exact ⟨h1, h2⟩

/-- A pivot is a radius from the centre. -/
theorem eq_piv_R {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (s : ℕ) (w : Fin k) (hw : w = x ∨ w = y) :
    (r.posAt s w 0 - cxAt r x y s) ^ 2 = (radAt r x y s) ^ 2 := by
  unfold cxAt radAt
  rw [div_pow, sq_abs]
  rcases hw with rfl | rfl <;> ring

/-- **C2, equal level** (PROVED): the last executed selections of `l` and of the other aligner `i`
are at one height `g`.  Records `eq_rec` of both selections; positions at both selecting *Look*s
(`eq_early`, `eq_hold`); `eq_pair` leaves only off-centre selectors on opposite sides with output
`align1` (`ln_two`); colour persistence `eq_persist` and the path invariant `eq_path` put both
reservations at least `R / 2` out on opposite sides (`eq_side_R`, `eq_sep2`). -/
theorem flc_al_eq (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k)
    (x y : Fin k) (t₀ t : ℕ) (hxy : ({x, y} : Finset (Fin k)) = {a, b}) (ht : t₀ ≤ t)
    (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hinv : ∀ s ≤ t + 1, Inv r s)
    (hent : Entrants r {a, b} (t + 1)) (hno : NoEntryRule r {a, b} t)
    (hX : ExpNoDodge r x y (t + 1)) (hA : ArrInv r x y t₀ (t + 1))
    (l : Fin k) (hev : r.ev t = .look l) (hidle : (r.state t).phase l = .idle)
    (hc : colAt r t l = cAlign1 ∨ colAt r t l = cAlign1o)
    (hmv : tgt r (t + 1) l ≠ r.posAt (t + 1) l)
    (i : Fin k) (hil : i ≠ l)
    (hci : colAt r (t + 1) i = cAlign1 ∨ colAt r (t + 1) i = cAlign1o)
    (u v : ℕ) (hu : SelRecE r t₀ t l u) (hv : SelRecE r t₀ t i v)
    (heq : r.posAt u l 1 = r.posAt v i 1) :
    ((r.state (t + 1)).phase i = .idle → ∀ p, (p = x ∨ p = y) →
      AlSideAt (r.posAt (t + 1) i 0) (cxAt r x y (t + 1)) (colAt r (t + 1) i)
        (r.posAt (t + 1) p 0) →
      ∀ z ∈ segment ℝ (r.posAt (t + 1) i)
          !₂[(r.posAt (t + 1) p 0 + cxAt r x y (t + 1)) / 2, r.posAt (t + 1) i 1],
        ∀ q ∈ res r (t + 1) l, 2 ≤ dist z q ∧
          ((z = r.posAt (t + 1) i ∧ q = r.posAt (t + 1) l) ∨ 2 < dist z q)) ∧
    (∀ w : P, (r.state (t + 1)).phase i = .moving w → ∀ p, (p = x ∨ p = y) →
      AlSideAt (w 0) (cxAt r x y (t + 1)) (colAt r (t + 1) i) (r.posAt (t + 1) p 0) →
      ∀ z ∈ segment ℝ w !₂[(r.posAt (t + 1) p 0 + cxAt r x y (t + 1)) / 2, w 1],
        ∀ q ∈ res r (t + 1) l, 2 ≤ dist z q ∧
          ((z = w ∧ q = r.posAt (t + 1) l) ∨ 2 < dist z q)) := by

  have hent' : Entrants r {x, y} (t + 1) := by rw [hxy]; exact hent
  have W : PhaseCertArrLook.AlW inst r d x y t₀ t := by
    refine PhaseCertArrLook.al_mk hadm hH hWin hent' (fun s h0 hs hex => ?_)
      (fun s hs => hinv s (by omega))
    rcases Nat.lt_or_ge t s with h | h
    · obtain rfl : s = t + 1 := by omega
      exact hA.2.2.2.1.2.2.2.2.2.2.2 hex
    · obtain ⟨-, -, -, -, hD, -⟩ := hH s h0 h
      exact hD.2.2.2.2.2.2.2 hex
  have hlk : ∀ m, r.posAt (t + 1) m = r.posAt t m ∧ colAt r (t + 1) m = colAt r t m :=
    fun m => fl_look r t l hev m
  have hci' : colAt r t i = cAlign1 ∨ colAt r t i = cAlign1o := by rw [← (hlk i).2]; exact hci
  obtain ⟨sl, σl, Rl⟩ := eq_rec W l u hu.1 hu.2.1 hu.2.2.1
  obtain ⟨si, σi, Ri⟩ := eq_rec W i v hv.1 hv.2.1 hv.2.2.1
  have hut := hu.2.1
  have hvt := hv.2.1
  have hslu := Rl.hlt
  have hsiv := Ri.hlt
  have Pl := eq_persist inst r d hadm l u hu hc
  have Pi := eq_persist inst r d hadm i v hv hci'
  have Pl1 : colAt r (u + 1) l = colAt r t l := Pl (u + 1) (by omega) (by omega)
  have Pi1 : colAt r (v + 1) i = colAt r t i := Pi (v + 1) (by omega) (by omega)
  have PathL := eq_path inst r d hadm l u t (colAt r t l) hc (eTgt r σl sl l) Rl.mv
    (fun w h1 h2 => Pl w h1 h2)
  have PathI := eq_path inst r d hadm i v (t + 1) (colAt r t i) hci' (eTgt r σi si i) Ri.mv
    (fun w h1 h2 => by
      rcases Nat.lt_or_ge t w with h | h
      · obtain rfl : w = t + 1 := by omega
        exact (hlk i).2
      · exact Pi w h1 h)
  have hcolt : ∀ j, (colAt r t j = cAlign1 ∨ colAt r t j = cAlign1o) → colAt r t j ∈ dodgeFam := by
    intro j h; rcases h with h | h <;> rw [h] <;> decide
  have PFl : ∀ w, sl < w → w ≤ t + 1 → PhaseCertArrLook.AlPF r x y w := by
    intro w h1 h2
    rcases le_or_gt w u with h | h
    · exact Rl.pf w h1 h
    · refine W.h8 w (by have := Rl.h0; omega) h2 ⟨l, ?_⟩
      have : colAt r w l = colAt r t l := by
        rcases Nat.lt_or_ge t w with h' | h'
        · obtain rfl : w = t + 1 := by omega
          exact (hlk l).2
        · exact Pl w h h'
      rw [this]; exact hcolt l hc
  have PFi : ∀ w, si < w → w ≤ t + 1 → PhaseCertArrLook.AlPF r x y w := by
    intro w h1 h2
    rcases le_or_gt w v with h | h
    · exact Ri.pf w h1 h
    · refine W.h8 w (by have := Ri.h0; omega) h2 ⟨i, ?_⟩
      have : colAt r w i = colAt r t i := by
        rcases Nat.lt_or_ge t w with h' | h'
        · obtain rfl : w = t + 1 := by omega
          exact (hlk i).2
        · exact Pi w h h'
      rw [this]; exact hcolt i hci'
  have Cl := eq_cxc inst r d hadm x y sl (t + 1) PFl
  have Ci := eq_cxc inst r d hadm x y si (t + 1) PFi
  set c := cxAt r x y (t + 1) with hcdef
  set R := radAt r x y (t + 1) with hRdef
  have hRge : 7 ≤ R := by
    have := PhaseCertArrLook.al_rad W sl Rl.h0 (by omega)
    rw [(Cl sl le_rfl (by omega)).2] at this; exact this
  have hg : r.posAt sl l 1 = r.posAt si i 1 := by
    rw [← Rl.still u hslu.le le_rfl, ← Ri.still v hsiv.le le_rfl]; exact heq
  have hsne : sl ≠ si := by
    intro h
    have h1 := Rl.look
    rw [h, Ri.look] at h1
    injection h1 with h1
    exact hil h1
  have key : colAt r t l = cAlign1 ∧ colAt r t i = cAlign1 ∧ ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      R ≤ e * (r.posAt sl l 0 - c) ∧ R ≤ -e * (r.posAt si i 0 - c) := by
    rcases lt_or_gt_of_ne hsne with hs | hs
    · have hp12 := eq_early W l i sl u si v σl σi Rl Ri (by omega) hs hg
        (fun w h1 h2 => (PathL w h1 h2).1)
      obtain ⟨o1, o2, e, he, h1, h2⟩ := eq_pair W l i hil.symm sl u si v σl σi Rl Ri (by omega)
        hs (fun h => by rw [Pl si h (by omega)]; rcases hc with h | h <;> rw [h] <;> decide) hg hp12 c R (Cl sl le_rfl (by omega)).1 (Cl si hs.le (by omega)).1
        (Cl si hs.le (by omega)).2
      exact ⟨by rw [← Pl1]; exact o1, by rw [← Pi1]; exact o2, e, he, h1, h2⟩
    · have hp12 := eq_early W i l si v sl u σi σl Ri Rl (by omega) hs hg.symm
        (fun w h1 h2 => (PathI w h1 (by omega)).1)
      obtain ⟨o1, o2, e, he, h1, h2⟩ := eq_pair W i l hil si v sl u σi σl Ri Rl (by omega)
        hs (fun h => by rw [Pi sl h (by omega)]; rcases hci' with h | h <;> rw [h] <;> decide) hg.symm hp12 c R (Ci si le_rfl (by omega)).1 (Ci sl hs.le (by omega)).1
        (Ci sl hs.le (by omega)).2
      refine ⟨by rw [← Pl1]; exact o2, by rw [← Pi1]; exact o1, -e, ?_, by linarith, by linarith⟩
      rcases he with rfl | rfl <;> norm_num
  obtain ⟨hcl, hcit, el, hel, hRl, hRi⟩ := key
  have hel' : -el = 1 ∨ -el = -1 := by rcases hel with rfl | rfl <;> norm_num
  have hTl := eq_tgt_xy r Rl.hσ sl l
  have hTi := eq_tgt_xy r Ri.hσ si i
  have hlT : R - 5 / 4 ≤ el * (eTgt r σl sl l 0 - c) := by
    have := abs_le.1 hTl.2; rcases hel with rfl | rfl <;> linarith [this.1, this.2]
  have hiT : R - 5 / 4 ≤ -el * (eTgt r σi si i 0 - c) := by
    have := abs_le.1 hTi.2; rcases hel with rfl | rfl <;> linarith [this.1, this.2]
  have hlpos : R - 5 / 4 ≤ el * (r.posAt t l 0 - c) := by
    have hs := (PathL t (by omega) le_rfl).1
    rw [Rl.pos1] at hs
    exact fl_seg (by linarith) hlT hs
  have hct : cxAt r x y t = c := (fl_cx r t l hev x y).symm
  have hRt : radAt r x y t = R := by
    show _ = radAt r x y (t + 1)
    unfold radAt; rw [(hlk x).1, (hlk y).1]
  -- the new reservation of `l`
  have htgt : ∃ w, (w = x ∨ w = y) ∧
      AlSideAt (r.posAt t l 0) (cxAt r x y t) (colAt r t l) (r.posAt t w 0) ∧
      tgt r (t + 1) l = !₂[(r.posAt t w 0 + cxAt r x y t) / 2, r.posAt t l 1] := by
    rcases si_cases (r.state t) (r.adv t) (r.ev t) l (r.state (t + 1)) rfl with
      ⟨-, hp⟩ | ⟨-, -, -, hp⟩ | ⟨he, -⟩ | ⟨y', q, he, -⟩ | ⟨y', he, -⟩
    · exfalso; apply hmv; unfold tgt; rw [hp, hidle]
    · obtain ⟨h1, h2, σ, hσ, htg⟩ := tgt_looked inst r d hadm (t + 1) l (r.adv t) _ hp
      rw [h1, h2, (hlk l).2, (hlk l).1] at htg
      have hO : ∀ z ∈ gviewF (r.state t).seen l, z.2 ∈ pivFam →
          z = (r.state t).seen x ∨ z = (r.state t).seen y := by
        intro z hz hzp
        obtain ⟨m, -, rfl⟩ := (Bridge.fb_mem_gviewF _ _ _).1 hz
        by_cases hm : m ∈ ({x, y} : Finset (Fin k))
        · rcases Finset.mem_insert.1 hm with h | h
          · left; rw [h]
          · right; rw [Finset.mem_singleton.1 h]
        · exact absurd (Finset.mem_union_right _ hzp) (hent' t (by omega) m hm)
      have h14 : 14 ≤ |r.posAt t x 0 - r.posAt t y 0| := (hH t ht le_rfl).2.2.1.2.2.2.2.2.1
      have huv0 : r.posAt t x 0 ≠ r.posAt t y 0 := by
        intro h; rw [h, sub_self, abs_zero] at h14; norm_num at h14
      rcases PhaseCertLookS1Align1.a1_tgt_side hσ (r.posAt t l) hc _ _ _ hO
          (by simp only [PhaseCertArrExp.seen_eq]; exact huv0) with h | ⟨w, hw, h, hs⟩
      · exfalso; apply hmv; rw [htg, h, (hlk l).1]
      · rcases hw with rfl | rfl
        · have e := htg.trans h
          simp only [PhaseCertArrExp.seen_eq] at e hs
          exact ⟨x, Or.inl rfl, hs, e⟩
        · have e := htg.trans h
          simp only [PhaseCertArrExp.seen_eq] at e hs
          exact ⟨y, Or.inr rfl, hs, e⟩
    · rw [hev] at he; cases he
    · rw [hev] at he; cases he
    · rw [hev] at he; cases he
  obtain ⟨wl, hwl, hsl, htl⟩ := htgt
  rw [hct, hcl] at hsl
  have hwR : el * (r.posAt t wl 0 - c) = R := by
    refine eq_side_R hel (by linarith) (by linarith) ?_ hsl
    have := eq_piv_R r x y t wl hwl
    rw [hct, hRt] at this; exact this
  have hres : ∀ q ∈ res r (t + 1) l, R / 2 ≤ el * (q 0 - c) := by
    intro q hq
    unfold res at hq
    rw [htl, hct, (hlk l).1] at hq
    refine fl_seg (by linarith) ?_ hq
    rw [PhaseCertArrDodge.dg_v0]; linarith
  have fin : ∀ st : P, R - 5 / 4 ≤ -el * (st 0 - c) → ∀ p, (p = x ∨ p = y) →
      AlSideAt (st 0) c cAlign1 (r.posAt (t + 1) p 0) →
      ∀ z ∈ segment ℝ st !₂[(r.posAt (t + 1) p 0 + c) / 2, st 1],
        ∀ q ∈ res r (t + 1) l, 2 ≤ dist z q ∧ ((z = st ∧ q = r.posAt (t + 1) l) ∨ 2 < dist z q) := by
    intro st hst p hp hs z hz q hq
    have hpR : -el * (r.posAt (t + 1) p 0 - c) = R :=
      eq_side_R hel' (by linarith) (by linarith) (eq_piv_R r x y (t + 1) p hp) hs
    have hz' : R / 2 ≤ -el * (z 0 - c) := by
      refine fl_seg (by linarith) ?_ hz
      rw [PhaseCertArrDodge.dg_v0]; linarith
    have h := eq_sep2 (z := z) (q := q) hel' (by linarith) hz' (by linarith [hres q hq])
    exact ⟨h.le, Or.inr h⟩
  have hci1 : colAt r (t + 1) i = cAlign1 := (hlk i).2.trans hcit
  refine ⟨fun hid p hp hs => ?_, fun w hmw p hp hs => ?_⟩
  · rw [hci1] at hs
    have hs' := (PathI (t + 1) (by omega) le_rfl).1
    rw [Ri.pos1] at hs'
    have hb : R - 5 / 4 ≤ -el * (r.posAt (t + 1) i 0 - c) :=
      fl_seg (by linarith) hiT hs'
    exact fin _ hb p hp hs
  · rw [hci1] at hs
    have hw := (PathI (t + 1) (by omega) le_rfl).2.1 w hmw
    subst hw
    exact fin _ hiT p hp hs

open PhaseCertArrDodge in
/-- **The new target of an aligner after its idle *Look*** (C2): when it moves, it heads to the
half-window point of a pivot `p ∈ {x, y}` on the `alignTgt` side (`AlSideAt`, `a1_tgt_side`). -/
theorem fl_al_tgt {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b x y : Fin k) (t₀ t : ℕ)
    (hxy : ({x, y} : Finset (Fin k)) = {a, b}) (harr : ArrInvW r x y t₀ t)
    (hent : Entrants r {a, b} t)
    (l : Fin k) (hev : r.ev t = .look l) (hidle : (r.state t).phase l = .idle)
    (hcol : colAt r t l = cAlign1 ∨ colAt r t l = cAlign1o)
    (hmv : tgt r (t + 1) l ≠ r.posAt (t + 1) l) :
    ∃ p, (p = x ∨ p = y) ∧
      AlSideAt (r.posAt t l 0) (cxAt r x y t) (colAt r t l) (r.posAt t p 0) ∧
      tgt r (t + 1) l = !₂[(r.posAt t p 0 + cxAt r x y t) / 2, r.posAt t l 1] := by
  have hmem : ∀ l, l ∈ ({x, y} : Finset (Fin k)) ↔ l ∈ ({a, b} : Finset (Fin k)) := by
    intro l; rw [hxy]
  have hx : x = a ∨ x = b := by simpa using (hmem x).1 (by simp)
  have hy : y = a ∨ y = b := by simpa using (hmem y).1 (by simp)
  have ha : a = x ∨ a = y := by simpa using (hmem a).2 (by simp)
  have hb : b = x ∨ b = y := by simpa using (hmem b).2 (by simp)
  have hcx : cxAt r x y t = cxAt r a b t := by
    unfold cxAt
    rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;> rw [h1, h2]
    · rcases hb with h | h <;> simp only [h, h1, h2]
    · ring
    · rcases ha with h | h <;> simp only [h, h1, h2]
  have hpi : r.posAt (t + 1) l = r.posAt t l := (fl_look r t l hev l).1
  have h14 : 14 ≤ |r.posAt t x 0 - r.posAt t y 0| := harr.2.2.1.2.2.2.2.2.1
  have huv : r.posAt t a 0 ≠ r.posAt t b 0 := by
    intro h
    rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;> rw [h1, h2] at h14 <;>
      first | (rw [h] at h14; norm_num at h14) | norm_num at h14
  have fin : ∀ p, (p = a ∨ p = b) →
      AlSideAt (r.posAt t l 0) (cxAt r a b t) (colAt r t l) (r.posAt t p 0) →
      tgt r (t + 1) l = !₂[(r.posAt t p 0 + cxAt r a b t) / 2, r.posAt t l 1] →
      ∃ p, (p = x ∨ p = y) ∧
        AlSideAt (r.posAt t l 0) (cxAt r x y t) (colAt r t l) (r.posAt t p 0) ∧
        tgt r (t + 1) l = !₂[(r.posAt t p 0 + cxAt r x y t) / 2, r.posAt t l 1] := by
    intro p hp hs htg
    refine ⟨p, ?_, by rw [hcx]; exact hs, by rw [hcx]; exact htg⟩
    rcases hp with h | h <;> rw [h]
    exacts [ha, hb]
  rcases si_cases (r.state t) (r.adv t) (r.ev t) l (r.state (t + 1)) rfl with
    ⟨hc, hp⟩ | ⟨-, -, hc, hp⟩ | ⟨he, -⟩ | ⟨y', q, he, -⟩ | ⟨y', he, -⟩
  · exfalso; apply hmv; unfold tgt; rw [hp, hidle]
  · have hci : colAt r (t + 1) l = colAt r t l := by unfold colAt; rw [hc]
    obtain ⟨h1, h2, σ, hσ, htg⟩ := tgt_looked inst r d hadm (t + 1) l (r.adv t) _ hp
    rw [h1, h2, hci, hpi] at htg
    have hO : ∀ z ∈ gviewF (r.state t).seen l, z.2 ∈ pivFam →
        z = (r.state t).seen a ∨ z = (r.state t).seen b := by
      intro z hz hzp
      obtain ⟨m, -, rfl⟩ := (Bridge.fb_mem_gviewF _ _ _).1 hz
      by_cases hl : m ∈ ({a, b} : Finset (Fin k))
      · rcases Finset.mem_insert.1 hl with h | h
        · left; rw [h]
        · right; rw [Finset.mem_singleton.1 h]
      · exact absurd (Finset.mem_union_right _ hzp) (hent t le_rfl m hl)
    rcases PhaseCertLookS1Align1.a1_tgt_side hσ (r.posAt t l) hcol _ _ _ hO huv with
      h | ⟨w, hw, h, hs⟩
    · exact (hmv (by rw [htg, h, hpi])).elim
    · rcases hw with rfl | rfl
      · exact fin a (Or.inl rfl) hs (by rw [htg, h]; rfl)
      · exact fin b (Or.inr rfl) hs (by rw [htg, h]; rfl)
  · rw [hev] at he; cases he
  · rw [hev] at he; cases he
  · rw [hev] at he; cases he

/-- **The history obligation of C2's dodger part** (`flc_al_fld_hist`): for every idle `move1`
robot `j` on side `e` and the pivot `p` that the aligner `l` heads to, either `j` is more than `2`
above `l` (then `j`'s whole dodge path is), or `l`'s half-window path lies on the side `-e`
(`p` on side `-e`, `l` not on side `e`). -/
def FldHist {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (t : ℕ) (l : Fin k) : Prop :=
  ∀ j, j ≠ l → colAt r t j = cMv1 → (r.state t).phase j = .idle → ∀ e : ℝ, (e = 1 ∨ e = -1) →
    0 < e * (r.posAt t j 0 - cxAt r x y t) → ∀ p, (p = x ∨ p = y) →
    AlSideAt (r.posAt t l 0) (cxAt r x y t) (colAt r t l) (r.posAt t p 0) →
    tgt r (t + 1) l = !₂[(r.posAt t p 0 + cxAt r x y t) / 2, r.posAt t l 1] →
    r.posAt t l 1 + 2 < r.posAt t j 1 ∨
      (e * (r.posAt t p 0 - cxAt r x y t) < 0 ∧ e * (r.posAt t l 0 - cxAt r x y t) ≤ 0)

open PhaseCertArrDodge PhaseCertPostLookMv in
/-- **C2, dodger part from the history obligation** (PROVED): `FLD` for a moving aligner `l` from
`FldHist`. Heights: `fl_dy`. Sides: `SegSeg.seg_pair_clear`, with the start clauses from
`AlignPath`/`DodgePath` at `t`, the far ends `h2` (height `L_p + 1`) and the half-window point
(`R/2` out on side `-e`), and disjointness by sides. -/
theorem flc_al_fld_of {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b x y : Fin k) (t₀ t : ℕ)
    (hxy : ({x, y} : Finset (Fin k)) = {a, b}) (harr : ArrInvW r x y t₀ t)
    (hWt : Win r x y t₀ t) (hent : Entrants r {a, b} t)
    (l : Fin k) (hev : r.ev t = .look l) (hidle : (r.state t).phase l = .idle)
    (hc : colAt r t l = cAlign1 ∨ colAt r t l = cAlign1o)
    (hmv : tgt r (t + 1) l ≠ r.posAt (t + 1) l) (hist : FldHist r x y t l) :
    FLD r x y t₀ t l := by
  have hP := fun m => (fl_look r t l hev m).1
  have hC := fun m => (fl_look r t l hev m).2
  have hcx : cxAt r x y (t + 1) = cxAt r x y t := by unfold cxAt; rw [hP x, hP y]
  obtain ⟨p, hp, hside, htg⟩ :=
    fl_al_tgt inst r d hadm a b x y t₀ t hxy harr hent l hev hidle hc hmv
  have hAP := hWt.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1
  have hDP := hWt.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1
  have hD := harr.2.2.2.2.1
  have h14 : 14 ≤ |r.posAt t x 0 - r.posAt t y 0| := harr.2.2.1.2.2.2.2.2.1
  have hR7 : 7 ≤ radAt r x y t := by unfold radAt; linarith
  have hR := eq_piv_R r x y t p hp
  set c := cxAt r x y t with hcdef
  set R := radAt r x y t with hRdef
  intro j hjl hcj hidj e he hje z hz q hq
  rw [hC j] at hcj
  have hidj' : (r.state t).phase j = .idle := by
    rw [← (PhaseCertArrExp.unch_of inst r d hadm t (Or.inl hev) j hjl).2.2.1]; exact hidj
  rw [hP j, hcx] at hje hz
  rw [hP j, hP l]
  have hq' : q ∈ segment ℝ (r.posAt t l) !₂[(r.posAt t p 0 + c) / 2, r.posAt t l 1] := by
    have e1 : res r (t + 1) l =
        segment ℝ (r.posAt t l) !₂[(r.posAt t p 0 + c) / 2, r.posAt t l 1] := by
      unfold res; rw [hP l, htg]
    rw [← e1]; exact hq
  have hl5 : r.posAt t l 1 + 5 < lpY r x t₀ :=
    (hD.2.1 l (hc.elim Or.inl (fun h => Or.inr (Or.inr h)))).1
  have hj2 : r.posAt t j 1 + 2 < lpY r x t₀ := by
    rcases (hD.2.2.2.1 j hcj).1.2 with h | h <;> linarith [h.1]
  have hres : ∀ m, r.posAt t m ∈ res r t m := fun m => left_mem_segment ℝ _ _
  set H : P := !₂[(r.posAt t p 0 + c) / 2, r.posAt t l 1] with hHdef
  have hH1 : H 1 = r.posAt t l 1 := by rw [hHdef, dg_v1]
  have hql : q 1 = r.posAt t l 1 := c2_seg_h rfl hH1 hq'
  rcases hist j hjl hcj hidj' e he hje p hp hside htg with hh | ⟨hpe, hle⟩
  · have hz1 : r.posAt t j 1 ≤ z 1 := dg_seg_ge le_rfl (by rw [dg_v1]; linarith) hz
    have hdy := fl_dy z q
    have h2 : 2 < dist z q := by
      have : 2 < |z 1 - q 1| := by rw [hql, abs_of_pos (by linarith)]; linarith
      linarith
    exact ⟨h2.le, Or.inr h2⟩
  · have he2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
    have hv2 : (e * (r.posAt t p 0 - c)) ^ 2 = R ^ 2 := by
      rw [mul_pow, show e ^ 2 = e * e by ring, he2, one_mul]; exact hR
    have hv : e * (r.posAt t p 0 - c) = -R := by
      have h0 : (e * (r.posAt t p 0 - c) + R) * (e * (r.posAt t p 0 - c) - R) = 0 := by
        rw [show (e * (r.posAt t p 0 - c) + R) * (e * (r.posAt t p 0 - c) - R) =
          (e * (r.posAt t p 0 - c)) ^ 2 - R ^ 2 by ring, hv2]; ring
      rcases mul_eq_zero.1 h0 with h | h
      · linarith
      · linarith
    have hH0 : e * (H 0 - c) = -R / 2 := by rw [hHdef, dg_v0]; linarith
    have side : ∀ w ∈ segment ℝ (r.posAt t j) !₂[c + 3 * e, lpY r x t₀ + 1],
        0 < e * (w 0 - c) := by
      intro w hw
      have h3 : 0 < e * ((!₂[c + 3 * e, lpY r x t₀ + 1] : P) 0 - c) := by
        rw [dg_v0]; rcases he with rfl | rfl <;> norm_num
      exact lt_of_lt_of_le (lt_min hje h3) (fl_seg (min_le_left _ _) (min_le_right _ _) hw)
    have lside : ∀ w ∈ segment ℝ (r.posAt t l) H, e * (w 0 - c) ≤ 0 := by
      intro w hw
      have := fl_seg (e := -e) (c := c) (B := 0) (by linarith) (by linarith) hw
      linarith
    refine SegSeg.seg_pair_clear ?_ ?_ ?_ ?_ ?_ z hz q hq'
    · intro w hw
      obtain ⟨h1, h2⟩ := hAP l hc hidle p hp hside j hjl w hw _ (hres j)
      rw [dist_comm] at h1 h2
      refine ⟨h1, ?_⟩
      rcases h2 with ⟨h, -⟩ | h
      · exact Or.inl h
      · exact Or.inr h
    · intro w hw
      obtain ⟨h1, h2⟩ := hDP j hcj hidj' e he hje l (Ne.symm hjl) w hw _ (hres l)
      refine ⟨h1, ?_⟩
      rcases h2 with ⟨h, -⟩ | h
      · exact Or.inl h
      · exact Or.inr h
    · intro w hw
      have hw1 : w 1 = r.posAt t l 1 := c2_seg_h rfl hH1 hw
      have hd := fl_dy (!₂[c + 3 * e, lpY r x t₀ + 1] : P) w
      rw [dg_v1, hw1, abs_of_pos (by linarith)] at hd
      linarith
    · intro w hw
      have h1 := side w hw
      have h2 := pm_dx he w H
      linarith
    · intro w hw w' hw' hww
      have h1 := side w hw
      have h2 := lside w' hw'
      rw [hww] at h1
      linarith

/-- **The record of a `move1` robot** `j` at `s`: its `DodgeSel` *Look* `m`, the pivots unmoved
since, its landing point `Z` (`3` higher, outward), `j` on the segment to `Z` since `m`. -/
structure MRec {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (t₀ : ℕ) (j : Fin k) (m s : ℕ) (σ : ℝ) (Z : P) : Prop where
  h0 : t₀ ≤ m
  hlt : m < s
  look : r.ev m = .look j
  om : colAt r m j = cOff ∨ colAt r m j = cMid
  hσ : σ = 1 ∨ σ = -1
  two : TwoPiv (flipO σ (viewAt r m j))
  sec : flipX σ (r.posAt m j) 1 = secY (flipO σ (viewAt r m j))
  dsel : DodgeSel (flipX σ (r.posAt m j)) (flipO σ (viewAt r m j))
  out : (gRule σ (r.posAt m j) (colAt r m j) (viewAt r m j)).1 = cMv1
  zy : Z 1 = r.posAt m j 1 + 3
  zout : 0 ≤ (r.posAt m j 0 - cxAt r x y m) * (Z 0 - r.posAt m j 0)
  px : r.posAt s x = r.posAt m x
  py : r.posAt s y = r.posAt m y
  pst : ∀ w, m ≤ w → w ≤ s → r.posAt w x = r.posAt m x ∧ r.posAt w y = r.posAt m y
  seg : ∀ w, m ≤ w → w ≤ s → r.posAt w j ∈ segment ℝ (r.posAt m j) Z
  mvz : ∀ z : P, (r.state s).phase j = .moving z → z = Z
  idz : (∀ z : P, (r.state s).phase j ≠ .moving z) → r.posAt s j = Z
  dg : ∀ w, m < w → w ≤ s → PrefreeInv.Dodger r w j

/-- Extends a `move1` record `R : MRec r x y t₀ j m s σ Z` by one step, to `MRec r x y t₀ j m (s + 1) σ Z`. The new step supplies `hdg` (`j` is a dodger at `s + 1`), the pivots `x` and `y` unmoved (`hx`, `hy`), `j` on the segment from its position at `m` to the landing point `Z` (`hseg`), and the moving/idle dichotomy at `s + 1` (`hmv`, `hid`); all earlier fields of `R` are carried over. -/
theorem MRec.step {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {x y : Fin k} {t₀ : ℕ} {j : Fin k} {m s : ℕ} {σ : ℝ} {Z : P}
    (R : MRec r x y t₀ j m s σ Z) (hdg : PrefreeInv.Dodger r (s + 1) j)
    (hx : r.posAt (s + 1) x = r.posAt s x) (hy : r.posAt (s + 1) y = r.posAt s y)
    (hseg : r.posAt (s + 1) j ∈ segment ℝ (r.posAt m j) Z)
    (hmv : ∀ z : P, (r.state (s + 1)).phase j = .moving z → z = Z)
    (hid : (∀ z : P, (r.state (s + 1)).phase j ≠ .moving z) → r.posAt (s + 1) j = Z) :
    MRec r x y t₀ j m (s + 1) σ Z :=
  ⟨R.h0, by have := R.hlt; omega, R.look, R.om, R.hσ, R.two, R.sec, R.dsel, R.out, R.zy, R.zout,
    hx.trans R.px, hy.trans R.py, fun w h1 h2 => by
      rcases Nat.lt_or_ge s w with h | h
      · obtain rfl : w = s + 1 := by omega
        exact ⟨hx.trans R.px, hy.trans R.py⟩
      · exact R.pst w h1 h, fun w h1 h2 => by
      rcases Nat.lt_or_ge s w with h | h
      · obtain rfl : w = s + 1 := by omega
        exact hseg
      · exact R.seg w h1 h, hmv, hid, fun w h1 h2 => by
      rcases Nat.lt_or_ge s w with h | h
      · obtain rfl : w = s + 1 := by omega
        exact hdg
      · exact R.dg w h1 h⟩

/-- Sign bookkeeping of an outward lean in a flipped frame. -/
theorem hs_alg {σ T p c D : ℝ} (hσ : σ * σ = 1) (hT : T = 1 ∨ T = -1)
    (hTp : 0 < T * (σ * p - σ * c)) (u1 : 0 ≤ T * (D - σ * p)) :
    0 ≤ (p - c) * (σ * D - p) := by
  have hT2 : T * T = 1 := by rcases hT with rfl | rfl <;> norm_num
  have e : (p - c) * (σ * D - p) = (T * (σ * p - σ * c)) * (T * (D - σ * p)) := by
    linear_combination (p - c) * p * hσ - (σ * p - σ * c) * (D - σ * p) * hT2
  rw [e]; exact mul_nonneg hTp.le u1

open PhaseCertArrLook PrefreeGeo in
/-- **Every `move1` robot has a record** (window induction). -/
theorem mv_rec {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (s : ℕ)
    (h0 : t₀ ≤ s) : s ≤ t → ∀ j, colAt r s j = cMv1 → ∃ m σ Z, MRec r x y t₀ j m s σ Z := by
  induction s, h0 using Nat.le_induction with
  | base =>
    intro hs j hc
    exfalso
    rcases readyW_cols (W.arr t₀ le_rfl hs).1 j with h | h | h <;> rw [h] at hc <;>
      exact absurd hc (by decide)
  | succ s h0 ih =>
    intro hs j hc
    obtain ⟨hx, hy⟩ := al_pf_step inst r d W.adm
      (W.h8 (s + 1) (by omega) (by omega) ⟨j, by rw [hc]; decide⟩)
    rcases al_rstep inst r d W.adm s j with ⟨hp, hcc, hph⟩ | ⟨-, hid, hp, hcc, hph⟩ |
      ⟨-, a, cf, hph, hp, hc1, hc2, σ, hσ, hcn, hpn⟩ | ⟨z, q, -, hph, hon, hcc, hph'⟩ |
      ⟨z, -, hph, hp, hcc, hph'⟩
    · obtain ⟨m, σ, Z, R⟩ := ih (by omega) j (by rw [← hcc]; exact hc)
      refine ⟨m, σ, Z, R.step (Or.inl (by rw [hc]; decide)) hx hy (by rw [hp]; exact R.seg s R.hlt.le le_rfl)
        (by rw [hph]; exact R.mvz) (fun h => by rw [hp]; exact R.idz fun z hz => h z (hph.trans hz))⟩
    · obtain ⟨m, σ, Z, R⟩ := ih (by omega) j (by rw [← hcc]; exact hc)
      refine ⟨m, σ, Z, R.step (Or.inl (by rw [hc]; decide)) hx hy (by rw [hp]; exact R.seg s R.hlt.le le_rfl)
        (fun z hz => by rw [hph] at hz; cases hz)
        (fun _ => by rw [hp]; exact R.idz fun z hz => by rw [hid] at hz; cases hz)⟩
    · rw [hc1, hc2] at hcn hpn
      have hcn' : colAt r (s + 1) j = (bRule (flipX σ (r.posAt s j)) (colAt r s j)
        (flipO σ (gviewF cf j))).1 := hcn
      have hpn' : (r.state (s + 1)).phase j = .moving (flipX σ (bRule (flipX σ (r.posAt s j))
        (colAt r s j) (flipO σ (gviewF cf j))).2) := hpn
      have hm1 : (bRule (flipX σ (r.posAt s j)) (colAt r s j) (flipO σ (gviewF cf j))).1 = cMv1 :=
        hcn'.symm.trans hc
      have hdf : (bRule (flipX σ (r.posAt s j)) (colAt r s j) (flipO σ (gviewF cf j))).1 ∈
          dodgeFam := by rw [hm1]; decide
      rcases al_src _ _ _ hdf with h | h | h | h | h | h
      rotate_left 2
      · exfalso
        rcases al_al1 (flipX σ (r.posAt s j)) _ h (flipO σ (gviewF cf j)) with ⟨-, hb⟩ | hb <;>
          rw [hb] at hm1
        · (dsimp only at hm1; exact absurd hm1 (by decide))
        · dsimp only at hm1; rcases h with h | h <;> rw [h] at hm1 <;> exact absurd hm1 (by decide)
      · -- `move1` stays
        obtain ⟨m, σ', Z, R⟩ := ih (by omega) j h
        have hpZ : r.posAt s j = Z := R.idz fun z hz => by rw [hph] at hz; cases hz
        rw [h] at hm1 hpn'
        rcases al_mv1 (flipX σ (r.posAt s j)) (flipO σ (gviewF cf j)) with ⟨-, hb⟩ | hb
        · rw [hb] at hm1; (dsimp only at hm1; exact absurd hm1 (by decide))
        · rw [hb, Bridge.fb_flip_flip hσ] at hpn'
          refine ⟨m, σ', Z, R.step (Or.inl (by rw [hc]; decide)) hx hy (by rw [hp]; exact R.seg s R.hlt.le le_rfl)
            (fun z hz => by rw [hpn'] at hz; cases hz; exact hpZ) (fun hn => ?_)⟩
          exact absurd hpn' (hn _)
      · exfalso; rw [h] at hm1
        rcases al_mv2 (flipX σ (r.posAt s j)) (flipO σ (gviewF cf j)) with ⟨-, hb⟩ | hb <;>
          rw [hb] at hm1 <;> (dsimp only at hm1; exact absurd hm1 (by decide))
      · exfalso; rw [h] at hm1
        rcases al_mv3 (flipX σ (r.posAt s j)) (flipO σ (gviewF cf j)) with ⟨-, hb⟩ | hb <;>
          rw [hb] at hm1 <;> (dsimp only at hm1; exact absurd hm1 (by decide))
      all_goals
        -- a fresh `DodgeSel`
        have hom : colAt r s j = cOff ∨ colAt r s j = cMid := by
          first | exact Or.inl h | exact Or.inr h
        obtain ⟨hT, hlow, hsec, hsel⟩ := al_off _ _ _ hom hdf
        rcases hsel with ⟨hD, hb⟩ | ⟨-, -, hb | hb⟩
        rotate_left
        · exfalso; rw [hb] at hm1; (dsimp only at hm1; exact absurd hm1 (by decide))
        · exfalso; rw [hb] at hm1; (dsimp only at hm1; exact absurd hm1 (by decide))
        have hout : (gRule σ (cf j).1 (cf j).2 (gviewF cf j)).1 ∈
            ({cAlign1, cMv1, cAlign1o} : Finset Col) := by
          rw [hc1, hc2, gRule_eq, hb]; show cMv1 ∈ ({cAlign1, cMv1, cAlign1o} : Finset Col)
          decide
        obtain ⟨-, -, -, -, -, hAH, -⟩ := W.win s h0 (by omega)
        obtain ⟨m, h1, h2, hev, hidm, hcf, hnc', -, -⟩ := hAH.2 j a cf hph hom ⟨σ, hσ, hout⟩
        have hsince := al_since inst r d W.adm j m hev hidm s hnc'
        obtain ⟨-, hpl, hcl⟩ := hsince s h2 le_rfl
        have hcm : colAt r m j = cOff ∨ colAt r m j = cMid := by rw [← hcl]; exact hom
        have hPF : ∀ u, m < u → u ≤ s → AlPF r x y u := by
          intro u hu hus
          refine al_pf_of (al_piv W u (by omega) (by omega)) fun hxx => ?_
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hEN, -⟩ := W.win u (by omega) (by omega)
          obtain ⟨g1, -, g3⟩ := hsince u hu hus
          have := (hEN hxx j).2 _ _ g1 (by rw [g3]; exact hcm) σ hσ
          rw [hcf] at hout
          exact this hout
        obtain ⟨hpa, hpb⟩ := al_static inst r d W.adm x y m s h2.le hPF
        have hO : gviewF cf j = viewAt r m j := by rw [hcf]; rfl
        rw [hO] at hb hT hsec hD hpn'
        rw [hpl] at hb hsec hD hpn'
        rw [hcl] at hb hpn'
        rw [hb] at hpn'
        obtain ⟨-, hcxv, -⟩ := al_view W m h1 (by omega) j hσ hT
        have hss := sq_sigma hσ
        obtain ⟨hT1, hTp⟩ := UpAngleFeas.sgn_cases hD.1
        obtain ⟨u1, -⟩ := UpAngleFeas.upDest'_shift (flipX σ (r.posAt m j))
          (flipO σ (viewAt r m j)) hT1
        generalize hTg : sgn (flipX σ (r.posAt m j) 0 - cx (flipO σ (viewAt r m j))) = T at hT1 hTp u1
        rw [hcxv, flip_apply0] at hTp
        rw [flip_apply0] at u1
        refine ⟨m, σ, flipX σ (upDest' (flipX σ (r.posAt m j)) (flipO σ (viewAt r m j))
          (sgn (flipX σ (r.posAt m j) 0 - cx (flipO σ (viewAt r m j)))) 3),
          ⟨h1, by omega, hev, hcm, hσ, hT, hsec, hD,
          by rw [gRule_eq]; exact congrArg Prod.fst hb, ?_, ?_,
          hx.trans hpa, hy.trans hpb, fun w hw1 hw2 => by
            rcases Nat.lt_or_ge s w with hw | hw
            · obtain rfl : w = s + 1 := by omega
              exact ⟨hx.trans hpa, hy.trans hpb⟩
            · exact al_static inst r d W.adm x y m w hw1 (fun u h1 h2 => hPF u h1 (h2.trans hw)),
          fun w hw1 hw2 => ?_, fun z hz => ?_, fun hn => ?_, fun w hw1 hw2 => ?_⟩⟩
        · rw [flip_apply1, UpAngleFeas.upDest'_y _ _ _ (by norm_num), flip_apply1]
        · rw [hTg, flip_apply0]
          exact hs_alg hss hT1 hTp u1
        · have : r.posAt w j = r.posAt m j := by
            rcases Nat.lt_or_ge s w with hw | hw
            · obtain rfl : w = s + 1 := by omega
              rw [hp, hpl]
            · rcases eq_or_lt_of_le hw1 with rfl | hw'
              · rfl
              · exact (hsince w hw' hw).2.1
          rw [this]; exact left_mem_segment ℝ _ _
        · rw [hpn'] at hz; injection hz with e; exact e.symm
        · exact absurd hpn' (hn _)
        · rcases Nat.lt_or_ge s w with hw | hw
          · obtain rfl : w = s + 1 := by omega
            exact Or.inl (by rw [hc]; decide)
          · obtain ⟨g1, -, g3⟩ := hsince w hw1 hw
            refine Or.inr ⟨_, _, g1, by rw [g3]; exact hcm, σ, hσ, ?_⟩
            rw [PhaseCertArrExp.gview_seen, PhaseCertArrExp.seen_eq, gRule_eq]
            exact congrArg Prod.fst hb
    · obtain ⟨m, σ, Z, R⟩ := ih (by omega) j (by rw [← hcc]; exact hc)
      have hz := R.mvz z hph
      subst hz
      refine ⟨m, σ, _, R.step (Or.inl (by rw [hc]; decide)) hx hy ?_ (fun z' hz' => by rw [hph'] at hz'; injection hz' with e; exact e.symm)
        (fun hn => absurd hph' (hn _))⟩
      exact (convex_segment _ _).segment_subset (R.seg s R.hlt.le le_rfl)
        (right_mem_segment ℝ _ _) hon
    · obtain ⟨m, σ, Z, R⟩ := ih (by omega) j (by rw [← hcc]; exact hc)
      have hz := R.mvz z hph
      subst hz
      refine ⟨m, σ, _, R.step (Or.inl (by rw [hc]; decide)) hx hy (by rw [hp]; exact right_mem_segment ℝ _ _)
        (fun z' hz' => by rw [hph'] at hz'; cases hz') (fun _ => hp)⟩

/-- The dodging and arc colours: a robot showing one never shows `off`/`mid` again. -/
def hsS : Finset Col := {cMv1, cMv2, cMv3, cMv4, cVertex, cEmove}

open PhaseCertArrLook PrefreeGeo in
/-- The colour rule preserves the dodging and arc colours: if `col ∈ hsS` (the colours `cMv1`, `cMv2`, `cMv3`, `cMv4`, `cVertex`, `cEmove`), then the colour output by `bRule p col O` is again in `hsS`. -/
theorem hs_rule (p : P) (col : Col) (O : Finset (P × Col)) (h : col ∈ hsS) :
    (bRule p col O).1 ∈ hsS := by
  simp only [hsS, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases al_mv1 p O with ⟨-, hb⟩ | hb <;> rw [hb]
    · exact (by decide : cMv2 ∈ hsS)
    · exact (by decide : cMv1 ∈ hsS)
  · rcases al_mv2 p O with ⟨-, hb⟩ | hb <;> rw [hb]
    · exact (by decide : cMv3 ∈ hsS)
    · exact (by decide : cMv2 ∈ hsS)
  · rcases al_mv3 p O with ⟨-, hb⟩ | hb <;> rw [hb]
    · exact (by decide : cMv4 ∈ hsS)
    · exact (by decide : cMv3 ∈ hsS)
  · rw [al_mv4]; exact (by decide : cVertex ∈ hsS)
  · rcases PhaseCertArrStepExpND.nd_vertex_out p O with hb | hb <;> rw [hb]
    · exact (by decide : cVertex ∈ hsS)
    · exact (by decide : cEmove ∈ hsS)
  · rw [al_emove]; exact (by decide : cVertex ∈ hsS)

/-- Once a robot shows a colour in `hsS` at time `s` in an admitted run, it keeps showing a colour in `hsS` at every later time `u ≥ s`. Each step either leaves the colour unchanged or applies `bRule`, which preserves `hsS` by `hs_rule`. -/
theorem hs_stay {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (s : ℕ) (j : Fin k)
    (h : colAt r s j ∈ hsS) : ∀ u, s ≤ u → colAt r u j ∈ hsS := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => exact h
  | succ u _ ih =>
    rcases PhaseCertArrStepExpND.nd_col_out inst r d hadm u j with h' | ⟨p, O, h'⟩
    · rw [h']; exact ih
    · rw [h']; exact hs_rule _ _ _ ih

theorem hs_cover : ∀ c : Col, c ∈ restFam → c ∉ hsS → ¬ (c = cOff ∨ c = cMid) →
    c = cAlign1 ∨ c = cAlign1o ∨ c = cAlign2 := by decide

open Classical in
/-- An executed selection in `[t₀, N)` gives a last one. -/
theorem hs_last {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {t₀ N : ℕ}
    {j : Fin k} (u : ℕ) (h0 : t₀ ≤ u) (hu : u < N) (hx : SelExec r j u) :
    ∃ u', SelRecE r t₀ N j u' := by
  have hne : ((Finset.Ico t₀ N).filter (fun v => SelExec r j v)).Nonempty :=
    ⟨u, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h0, hu⟩, hx⟩⟩
  obtain ⟨v, hv, hmax⟩ := ((Finset.Ico t₀ N).filter (fun v => SelExec r j v)).exists_max_image
    id hne
  obtain ⟨hv1, hv2⟩ := Finset.mem_filter.1 hv
  obtain ⟨a1, a2⟩ := Finset.mem_Ico.1 hv1
  refine ⟨v, a1, a2, hv2, fun w h1 h2 hw => ?_⟩
  have := hmax w (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, h2⟩, hw⟩)
  simp only [id] at this
  omega

/-- Heights along a rising segment of height `3`. -/
theorem hs_seg {a Z z : P} (hZ : Z 1 = a 1 + 3) (hz : z ∈ segment ℝ a Z) :
    a 1 ≤ z 1 ∧ z 1 ≤ a 1 + 3 ∧ (z 1 = a 1 → z = a) := by
  obtain ⟨τ, h0, h1, hz⟩ := PhaseCertArrExp.seg_coord hz
  have e1 : z 1 = a 1 + 3 * τ := by rw [hz 1, hZ]; ring
  refine ⟨by linarith, by linarith, fun h => ?_⟩
  have hτ : τ = 0 := by linarith
  apply point_ext
  · rw [hz 0, hτ]; ring
  · rw [hz 1, hτ]; ring

open PhaseCertArrLook in
/-- **A robot that left `off`/`mid` since `t₀` is a level higher** (C2, dodger part): if `j`
shows `off`/`mid` at `m` but some other colour at `w ∈ [t₀, m]`, it executed a selection at a
level not below the floor `g` of a robot `l` (by `al_low` at that selection), and it is `3`
above that level (`SelHist` (1)). -/
theorem hs_left {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (j l : Fin k)
    (hjx : j ≠ x) (hjy : j ≠ y) (m : ℕ) (hm0 : t₀ ≤ m) (hmt : m ≤ t)
    (hom : colAt r m j = cOff ∨ colAt r m j = cMid) (g : ℝ)
    (hl : ∀ w, t₀ ≤ w → w ≤ t → g ≤ r.posAt w l 1 ∧ r.posAt w l 1 + 2 < lpY r x t₀)
    (w : ℕ) (hw0 : t₀ ≤ w) (hwm : w ≤ m) (hw : ¬ (colAt r w j = cOff ∨ colAt r w j = cMid)) :
    g + 3 ≤ r.posAt m j 1 := by
  have hR := ((W.arr w hw0 (hwm.trans hmt)).2.2.2.1).1 j hjx hjy
  have hex : ∃ u, t₀ ≤ u ∧ u < m ∧ SelExec r j u := by
    by_cases hS : colAt r w j ∈ hsS
    · exfalso
      have := hs_stay inst r d W.adm w j hS m hwm
      rcases hom with h | h <;> rw [h] at this <;> exact absurd this (by decide)
    · have hal := hs_cover _ hR hS hw
      obtain ⟨u, hu⟩ := (win_selHist (W.win w hw0 (hwm.trans hmt))).2.1 j
        (by rcases hal with h | h | h <;> simp [h])
      exact ⟨u, hu.1, by have := hu.2.1; omega, hu.2.2.1⟩
  obtain ⟨u, hu0, hum, hux⟩ := hex
  obtain ⟨u', hu'⟩ := hs_last u hu0 hum hux
  have hSH := win_selHist (W.win m hm0 hmt)
  have hwc : colAt r m j ∈ waitingCol := by rcases hom with h | h <;> rw [h] <;> decide
  obtain ⟨-, -, -, hh⟩ := hSH.1 j u' hwc hu'
  have e3 : r.posAt m j 1 = r.posAt u' j 1 + 3 := hh (Or.inr (by
    rcases hom with h | h <;> rw [h] <;> exact ⟨by decide, by decide⟩))
  have hu't := hu'.2.1
  obtain ⟨s', σ', R'⟩ := eq_rec W j u' hu'.1 (by omega) hu'.2.2.1
  have hst := R'.still u' R'.hlt.le le_rfl
  have hs't := R'.hlt
  rcases al_low W s' R'.h0 (by omega) j R'.hσ R'.two R'.sec l with h | h
  · have := (hl s' R'.h0 (by omega)).1; rw [e3, hst]; linarith
  · have := (hl s' R'.h0 (by omega)).2; linarith

open PhaseCertArrLook in
/-- **No dodger on the line of a selector** (C2, dodger part): at the selecting *Look* `s` of `l` no
robot of its line is at the point from which it is dodging (record `MRec` up to `t'`): a later dodge
*Look* is `ln_dodge_lt`, and no robot dodges at `s` itself. -/
theorem ln_dodge {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (l j : Fin k)
    (hjl : j ≠ l) (s t' m : ℕ) (h0 : t₀ ≤ s) {e : ℝ} {c : Col} {z : P}
    (S : PrefreeSel.SelF r x y t₀ s l e c z) {σ : ℝ} {Z : P} (Rj : MRec r x y t₀ j m t' σ Z)
    (ht' : t' ≤ t) (hs : s ≤ t') (hne : m ≠ s) (hpos : r.posAt s j = r.posAt m j)
    (hy : r.posAt m j 1 = r.posAt s l 1) (hPF : ∀ w, s < w → w ≤ m → AlPF r x y w) : False := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact S.nd j (Rj.dg s h hs)
  · exact ln_dodge_lt W l j hjl s m h0 h (Rj.hlt.le.trans ht') S Rj.om σ Rj.hσ Rj.out hpos
      (by rw [hpos]; exact hy) hPF

open PhaseCertArrLook in
/-- **C2, dodger part, history obligation** (PROVED): for every idle `move1` robot `j` and the
pivot the moving aligner `l` heads to, `j` is more than `2` above `l`, or `l`'s half-window path
lies on the side opposite to `j`. Levels: `l` stays between its level `g` and `g + 3` since `t₀`
(`eq_hold`, `eq_path`); `j`'s `DodgeSel` level `g_j ≥ g` (`al_low`), and `g_j > g + 2` gives the
first disjunct (`mv_rec`: `j` idle at `g_j + 3`). Otherwise `j` stands on line `g` at `l`'s
selecting *Look* (`al_low` and `mv_rec` if `j` selected first; `OffStill`, or `hs_left` if `j`
left `off`/`mid`, if `l` selected first), which `ln_dodge` excludes. -/
theorem flc_al_fld_hist (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k)
    (x y : Fin k) (t₀ t : ℕ) (hxy : ({x, y} : Finset (Fin k)) = {a, b}) (ht : t₀ ≤ t)
    (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hinv : ∀ s ≤ t + 1, Inv r s)
    (hent : Entrants r {a, b} (t + 1)) (hno : NoEntryRule r {a, b} t)
    (hX : ExpNoDodge r x y (t + 1)) (hA : ArrInv r x y t₀ (t + 1))
    (l : Fin k) (hev : r.ev t = .look l) (hidle : (r.state t).phase l = .idle)
    (hc : colAt r t l = cAlign1 ∨ colAt r t l = cAlign1o)
    (hmv : tgt r (t + 1) l ≠ r.posAt (t + 1) l) :
    FldHist r x y t l := by
  clear hk hinj hfat hno hX hev hmv
  intro j hjl hcj hidj e he hje p hp hside htgt
  have hent' : Entrants r {x, y} (t + 1) := by rw [hxy]; exact hent
  have W : PhaseCertArrLook.AlW inst r d x y t₀ t := by
    refine PhaseCertArrLook.al_mk hadm hH hWin hent' (fun s h0 hs hex => ?_)
      (fun s hs => hinv s (by omega))
    rcases Nat.lt_or_ge t s with h | h
    · obtain rfl : s = t + 1 := by omega
      exact hA.2.2.2.1.2.2.2.2.2.2.2 hex
    · obtain ⟨-, -, -, -, hD, -⟩ := hH s h0 h
      exact hD.2.2.2.2.2.2.2 hex
  -- the aligner `l`: its last executed selection and its selecting *Look* `sl`
  obtain ⟨u, hu, -, -⟩ := c2_height (win_selHist (hWin t ht le_rfl)) l hc
  have hut := hu.2.1
  obtain ⟨sl, σl, Rl⟩ := eq_rec W l u hu.1 hut hu.2.2.1
  have hslu := Rl.hlt
  have Pl := eq_persist inst r d hadm l u hu hc
  have PathL := eq_path inst r d hadm l u t (colAt r t l) hc (eTgt r σl sl l) Rl.mv
    (fun w h1 h2 => Pl w h1 h2)
  have hTl := eq_tgt_xy r Rl.hσ sl l
  have hnm : ∀ z : P, (r.state t).phase l ≠ .moving z := fun z hz => by
    rw [hidle] at hz; cases hz
  have hlt : r.posAt t l = eTgt r σl sl l := (PathL t (by omega) le_rfl).2.2 hnm
  have hout_l : (gRule σl (r.posAt sl l) (colAt r sl l) (viewAt r sl l)).1 = cAlign1 ∨
      (gRule σl (r.posAt sl l) (colAt r sl l) (viewAt r sl l)).1 = cAlign1o := by
    have e : (gRule σl (r.posAt sl l) (colAt r sl l) (viewAt r sl l)).1 = colAt r (u + 1) l := by
      rw [gRule_eq]; exact congrArg Prod.fst Rl.rule
    rw [e]; exact Rl.out
  have Hold := eq_hold W sl Rl.h0 (by omega) l Rl.om σl Rl.hσ hout_l
  have hg8 := Rl.high
  have hlH : ∀ w, t₀ ≤ w → w ≤ t →
      r.posAt sl l 1 ≤ r.posAt w l 1 ∧ r.posAt w l 1 + 2 < lpY r x t₀ := by
    intro w h1 h2
    have key : r.posAt sl l 1 ≤ r.posAt w l 1 ∧ r.posAt w l 1 ≤ r.posAt sl l 1 + 3 := by
      rcases le_or_gt w u with h | h
      · rcases le_or_gt w sl with h' | h'
        · rw [Hold w h1 h']; constructor <;> linarith
        · rw [Rl.still w h'.le h]; constructor <;> linarith
      · have hs := (PathL w (by omega) h2).1
        rw [Rl.pos1] at hs
        obtain ⟨a1, a2, -⟩ := hs_seg hTl.1 hs
        exact ⟨a1, a2⟩
    exact ⟨key.1, by linarith [key.2]⟩
  have hcolt : colAt r t l ∈ dodgeFam := by rcases hc with h | h <;> rw [h] <;> decide
  have PFl : ∀ w, sl < w → w ≤ t → AlPF r x y w := by
    intro w h1 h2
    rcases le_or_gt w u with h | h
    · exact Rl.pf w h1 h
    · exact W.h8 w (by have := Rl.h0; omega) (by omega) ⟨l, by rw [Pl w h h2]; exact hcolt⟩
  have Cl := eq_cxc inst r d hadm x y sl t PFl
  -- the `move1` robot `j`: its `DodgeSel` *Look* `m`
  have hPt := (hH t ht le_rfl).2.2.1
  have hjx : j ≠ x := by
    intro h; have := hPt.1; rw [← h, hcj] at this; exact absurd this (by decide)
  have hjy : j ≠ y := by
    intro h; have := hPt.2.1; rw [← h, hcj] at this; exact absurd this (by decide)
  obtain ⟨m, σj, Z, Rj⟩ := mv_rec W t ht le_rfl j hcj
  have hjZ : r.posAt t j = Z := Rj.idz fun z hz => by rw [hidj] at hz; cases hz
  have hmt := Rj.hlt
  have hcxm : cxAt r x y t = cxAt r x y m := by unfold cxAt; rw [Rj.px, Rj.py]
  have hrdm : radAt r x y t = radAt r x y m := by unfold radAt; rw [Rj.px, Rj.py]
  have hD1 := (W.arr m Rj.h0 hmt.le).2.2.2.2.1.1 j Rj.om
  have hgj : r.posAt m j 1 + 5 < lpY r x t₀ := by rcases hD1 with h | ⟨h, -⟩ <;> linarith
  -- heights: `j` far above `l`, or at the same level
  by_cases hhi : r.posAt sl l 1 + 2 < r.posAt m j 1
  · left
    rw [hlt, hTl.1, hjZ, Rj.zy]; linarith
  right
  push Not at hhi
  have hge : r.posAt sl l 1 ≤ r.posAt m j 1 := by
    rcases al_low W m Rj.h0 hmt.le j Rj.hσ Rj.two Rj.sec l with h | h
    · linarith [(hlH m Rj.h0 hmt.le).1]
    · linarith [(hlH m Rj.h0 hmt.le).2]
  have hsne : m ≠ sl := by
    intro h; have h1 := Rj.look; rw [h, Rl.look] at h1; injection h1 with h1; exact hjl h1.symm
  have key : r.posAt sl j = r.posAt m j ∧ r.posAt m j 1 = r.posAt sl l 1 := by
    rcases lt_or_gt_of_ne hsne with hlt' | hgt'
    · obtain ⟨a1, a2, a3⟩ := hs_seg Rj.zy (Rj.seg sl hlt'.le (by omega))
      rcases al_low W sl Rl.h0 (by omega) l Rl.hσ Rl.two Rl.sec j with h | h
      · have e : r.posAt sl j 1 = r.posAt m j 1 := by linarith
        exact ⟨a3 e, by linarith⟩
      · exfalso; linarith
    · by_cases hoff : ∀ w, t₀ ≤ w → w ≤ m → colAt r w j = cOff ∨ colAt r w j = cMid
      · have hOS : ∀ w, t₀ ≤ w → w ≤ m → r.posAt w j = r.posAt t₀ j := fun w h1 h2 =>
          (W.win w h1 (by omega)).2.2.2.2.2.2.2.2.1 j
            (fun v hv1 hv2 => hoff v hv1 (hv2.trans h2))
        have e : r.posAt sl j = r.posAt m j := by
          rw [hOS sl Rl.h0 (by omega), hOS m Rj.h0 le_rfl]
        refine ⟨e, ?_⟩
        rcases al_low W sl Rl.h0 (by omega) l Rl.hσ Rl.two Rl.sec j with h | h
        · rw [e] at h; linarith
        · rw [e] at h; linarith
      · exfalso
        push Not at hoff
        obtain ⟨w, hw0, hwm, hw1, hw2⟩ := hoff
        have := hs_left W j l hjx hjy m Rj.h0 hmt.le Rj.om (r.posAt sl l 1) hlH w hw0 hwm
          (fun h => h.elim hw1 hw2)
        linarith
  obtain ⟨hpos, hlev⟩ := key
  obtain ⟨e, z, Sl⟩ := er_sel W Rl (by omega)
  exact (ln_dodge W l j hjl sl t m Rl.h0 Sl Rj le_rfl (by omega) hsne hpos hlev
    (fun w a b => PFl w a (b.trans hmt.le))).elim

/-- **C2, dodger part** (PROVED): `flc_al_fld_of` from the history obligation
`flc_al_fld_hist`. -/
theorem flc_al_fld (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k)
    (x y : Fin k) (t₀ t : ℕ) (hxy : ({x, y} : Finset (Fin k)) = {a, b}) (ht : t₀ ≤ t)
    (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hinv : ∀ s ≤ t + 1, Inv r s)
    (hent : Entrants r {a, b} (t + 1)) (hno : NoEntryRule r {a, b} t)
    (hX : ExpNoDodge r x y (t + 1)) (hA : ArrInv r x y t₀ (t + 1))
    (l : Fin k) (hev : r.ev t = .look l) (hidle : (r.state t).phase l = .idle)
    (hc : colAt r t l = cAlign1 ∨ colAt r t l = cAlign1o)
    (hmv : tgt r (t + 1) l ≠ r.posAt (t + 1) l) :
    FLD r x y t₀ t l := by
  exact flc_al_fld_of inst r d hadm a b x y t₀ t hxy (hH t ht le_rfl) (hWin t ht le_rfl)
    (fun s hs m hm => hent s (by omega) m hm) l hev hidle hc hmv
    (flc_al_fld_hist k inst hk hinj hfat r d hadm a b x y t₀ t hxy ht hH hWin hinv hent hno hX hA
      l hev hidle hc hmv)

/-- **C2**: an idle *Look* of an `align1`/`align1o` robot: quiet (`fl_quiet`), different levels
(`c2_split`), equal level `flc_al_eq`; dodger part `flc_al_fld` (all PROVED). -/
theorem flc_al (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k)
    (x y : Fin k) (t₀ t : ℕ) (hxy : ({x, y} : Finset (Fin k)) = {a, b}) (ht : t₀ ≤ t)
    (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hinv : ∀ s ≤ t + 1, Inv r s)
    (hent : Entrants r {a, b} (t + 1)) (hno : NoEntryRule r {a, b} t)
    (hX : ExpNoDodge r x y (t + 1)) (hA : ArrInv r x y t₀ (t + 1))
    (l : Fin k) (hev : r.ev t = .look l) (hidle : (r.state t).phase l = .idle)
    (hc : colAt r t l = cAlign1 ∨ colAt r t l = cAlign1o) :
    FLA r x y t l ∧ FLD r x y t₀ t l := by
  by_cases hst : tgt r (t + 1) l = r.posAt (t + 1) l
  · exact fl_quiet inst r d hadm x y t₀ t (hWin t ht le_rfl) l hev hidle hst
  have hWt := hWin t ht le_rfl
  refine ⟨⟨?_, ?_⟩, flc_al_fld k inst hk hinj hfat r d hadm a b x y t₀ t hxy ht hH hWin hinv hent hno hX hA l hev hidle hc hst⟩
  · intro i hil hci hid p hp hs z hz q hq
    rcases c2_split inst r d hadm x y t₀ t hWt l hev hidle hc i hil hci with
      ⟨u, v, hu, hv, heq⟩ | ⟨h1, -⟩
    · exact (flc_al_eq k inst hk hinj hfat r d hadm a b x y t₀ t hxy ht hH hWin hinv hent hno hX hA l hev hidle hc hst i hil hci u v hu hv heq).1 hid p hp hs z hz q hq
    · have h := h1 hid _ z hz q hq
      exact ⟨h.le, Or.inr h⟩
  · intro i w hil hci hid p hp hs z hz q hq
    rcases c2_split inst r d hadm x y t₀ t hWt l hev hidle hc i hil hci with
      ⟨u, v, hu, hv, heq⟩ | ⟨-, h2⟩
    · exact (flc_al_eq k inst hk hinj hfat r d hadm a b x y t₀ t hxy ht hH hWin hinv hent hno hX hA l hev hidle hc hst i hil hci u v hu hv heq).2 w hid p hp hs z hz q hq
    · have h := h2 w hid _ z hz q hq
      exact ⟨h.le, Or.inr h⟩

open PhaseCertArrLook in
/-- **History of an aligner against an idle `move1` robot** (C3, aligner part): the argument of
`flc_al_fld_hist`, stated for the aligner's path start `eTgt` (its landing point, idle or still
moving to it). -/
theorem mh_hist {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (ht : t₀ ≤ t)
    (l : Fin k) (hc : colAt r t l = cAlign1 ∨ colAt r t l = cAlign1o) (u sl : ℕ) (σl : ℝ)
    (hu : SelRecE r t₀ t l u) (Rl : ERec r x y t₀ l sl u σl)
    (j : Fin k) (hjl : j ≠ l) (hcj : colAt r t j = cMv1) (hidj : (r.state t).phase j = .idle)
    (e : ℝ) (he : e = 1 ∨ e = -1) (hje : 0 < e * (r.posAt t j 0 - cxAt r x y t))
    (p : Fin k)
    (hside : AlSideAt (eTgt r σl sl l 0) (cxAt r x y t) (colAt r t l) (r.posAt t p 0)) :
    eTgt r σl sl l 1 + 2 < r.posAt t j 1 ∨
      (e * (r.posAt t p 0 - cxAt r x y t) < 0 ∧ e * (eTgt r σl sl l 0 - cxAt r x y t) ≤ 0) := by
  have hadm := W.adm
  have hut := hu.2.1
  have hslu := Rl.hlt
  have Pl := eq_persist inst r d hadm l u hu hc
  have PathL := eq_path inst r d hadm l u t (colAt r t l) hc (eTgt r σl sl l) Rl.mv
    (fun w h1 h2 => Pl w h1 h2)
  have hTl := eq_tgt_xy r Rl.hσ sl l
  have hout_l : (gRule σl (r.posAt sl l) (colAt r sl l) (viewAt r sl l)).1 = cAlign1 ∨
      (gRule σl (r.posAt sl l) (colAt r sl l) (viewAt r sl l)).1 = cAlign1o := by
    have e : (gRule σl (r.posAt sl l) (colAt r sl l) (viewAt r sl l)).1 = colAt r (u + 1) l := by
      rw [gRule_eq]; exact congrArg Prod.fst Rl.rule
    rw [e]; exact Rl.out
  have Hold := eq_hold W sl Rl.h0 (by omega) l Rl.om σl Rl.hσ hout_l
  have hg8 := Rl.high
  have hlH : ∀ w, t₀ ≤ w → w ≤ t →
      r.posAt sl l 1 ≤ r.posAt w l 1 ∧ r.posAt w l 1 + 2 < lpY r x t₀ := by
    intro w h1 h2
    have key : r.posAt sl l 1 ≤ r.posAt w l 1 ∧ r.posAt w l 1 ≤ r.posAt sl l 1 + 3 := by
      rcases le_or_gt w u with h | h
      · rcases le_or_gt w sl with h' | h'
        · rw [Hold w h1 h']; constructor <;> linarith
        · rw [Rl.still w h'.le h]; constructor <;> linarith
      · have hs := (PathL w (by omega) h2).1
        rw [Rl.pos1] at hs
        obtain ⟨a1, a2, -⟩ := hs_seg hTl.1 hs
        exact ⟨a1, a2⟩
    exact ⟨key.1, by linarith [key.2]⟩
  have hcolt : colAt r t l ∈ dodgeFam := by rcases hc with h | h <;> rw [h] <;> decide
  have PFl : ∀ w, sl < w → w ≤ t → AlPF r x y w := by
    intro w h1 h2
    rcases le_or_gt w u with h | h
    · exact Rl.pf w h1 h
    · exact W.h8 w (by have := Rl.h0; omega) (by omega) ⟨l, by rw [Pl w h h2]; exact hcolt⟩
  have Cl := eq_cxc inst r d hadm x y sl t PFl
  have hPt := (W.arr t ht le_rfl).2.2.1
  have hjx : j ≠ x := by
    intro h; have := hPt.1; rw [← h, hcj] at this; exact absurd this (by decide)
  have hjy : j ≠ y := by
    intro h; have := hPt.2.1; rw [← h, hcj] at this; exact absurd this (by decide)
  obtain ⟨m, σj, Z, Rj⟩ := mv_rec W t ht le_rfl j hcj
  have hjZ : r.posAt t j = Z := Rj.idz fun z hz => by rw [hidj] at hz; cases hz
  have hmt := Rj.hlt
  have hcxm : cxAt r x y t = cxAt r x y m := by unfold cxAt; rw [Rj.px, Rj.py]
  have hrdm : radAt r x y t = radAt r x y m := by unfold radAt; rw [Rj.px, Rj.py]
  by_cases hhi : r.posAt sl l 1 + 2 < r.posAt m j 1
  · left
    rw [hTl.1, hjZ, Rj.zy]; linarith
  right
  push Not at hhi
  have hsne : m ≠ sl := by
    intro h; have h1 := Rj.look; rw [h, Rl.look] at h1; injection h1 with h1; exact hjl h1.symm
  have hge : r.posAt sl l 1 ≤ r.posAt m j 1 := by
    rcases al_low W m Rj.h0 hmt.le j Rj.hσ Rj.two Rj.sec l with h | h
    · linarith [(hlH m Rj.h0 hmt.le).1]
    · linarith [(hlH m Rj.h0 hmt.le).2]
  have key : r.posAt sl j = r.posAt m j ∧ r.posAt m j 1 = r.posAt sl l 1 := by
    rcases lt_or_gt_of_ne hsne with hlt' | hgt'
    · obtain ⟨a1, a2, a3⟩ := hs_seg Rj.zy (Rj.seg sl hlt'.le (by omega))
      rcases al_low W sl Rl.h0 (by omega) l Rl.hσ Rl.two Rl.sec j with h | h
      · have e : r.posAt sl j 1 = r.posAt m j 1 := by linarith
        exact ⟨a3 e, by linarith⟩
      · exfalso; linarith
    · by_cases hoff : ∀ w, t₀ ≤ w → w ≤ m → colAt r w j = cOff ∨ colAt r w j = cMid
      · have hOS : ∀ w, t₀ ≤ w → w ≤ m → r.posAt w j = r.posAt t₀ j := fun w h1 h2 =>
          (W.win w h1 (by omega)).2.2.2.2.2.2.2.2.1 j
            (fun v hv1 hv2 => hoff v hv1 (hv2.trans h2))
        have e : r.posAt sl j = r.posAt m j := by
          rw [hOS sl Rl.h0 (by omega), hOS m Rj.h0 le_rfl]
        refine ⟨e, ?_⟩
        rcases al_low W sl Rl.h0 (by omega) l Rl.hσ Rl.two Rl.sec j with h | h
        · rw [e] at h; linarith
        · rw [e] at h; linarith
      · exfalso
        push Not at hoff
        obtain ⟨w, hw0, hwm, hw1, hw2⟩ := hoff
        have := hs_left W j l hjx hjy m Rj.h0 hmt.le Rj.om (r.posAt sl l 1) hlH w hw0 hwm
          (fun h => h.elim hw1 hw2)
        linarith
  obtain ⟨hpos, hlev⟩ := key
  obtain ⟨e, z, Sl⟩ := er_sel W Rl (by omega)
  exact (ln_dodge W l j hjl sl t m Rl.h0 Sl Rj le_rfl (by omega) hsne hpos hlev
    (fun w a b => PFl w a (b.trans hmt.le))).elim

open PhaseCertArrDodge PhaseCertPostLookMv PhaseCertArrLook in
/-- **C3, aligner part** (PROVED): at an idle *Look* of a `move1` robot `l`, its new reservation
(on its `DodgePath` segment, `fl_mv1_path`) is clear of every held `AlignPath`/`AlignPathMv` path.
History (`mh_hist`, the argument of `flc_al_fld_hist` from the aligner's landing point `eTgt`):
`l` is more than `2` above the aligner's path, or the path lies on the side opposite to `l`; then
`SegSeg.seg_pair_clear` with the start clauses from `DodgePath`/`AlignPath`/`AlignPathMv` at `t`,
the far ends by heights (`h2` at `L_p + 1`) and sides (half-window point `R/2` out), and
disjointness by sides. -/
theorem flc_mv1_al (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k)
    (x y : Fin k) (t₀ t : ℕ) (hxy : ({x, y} : Finset (Fin k)) = {a, b}) (ht : t₀ ≤ t)
    (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hinv : ∀ s ≤ t + 1, Inv r s)
    (hent : Entrants r {a, b} (t + 1)) (hno : NoEntryRule r {a, b} t)
    (hX : ExpNoDodge r x y (t + 1)) (hA : ArrInv r x y t₀ (t + 1))
    (l : Fin k) (hev : r.ev t = .look l) (hidle : (r.state t).phase l = .idle)
    (hc : colAt r t l = cMv1) :
    FLA r x y t l := by
  clear hk hinj hfat hno
  have hWt := hWin t ht le_rfl
  have hent' : Entrants r {x, y} (t + 1) := by rw [hxy]; exact hent
  have W : AlW inst r d x y t₀ t := by
    refine PhaseCertArrLook.al_mk hadm hH hWin hent' (fun s h0 hs hex => ?_)
      (fun s hs => hinv s (by omega))
    rcases Nat.lt_or_ge t s with h | h
    · obtain rfl : s = t + 1 := by omega
      exact hA.2.2.2.1.2.2.2.2.2.2.2 hex
    · obtain ⟨-, -, -, -, hD, -⟩ := hH s h0 h
      exact hD.2.2.2.2.2.2.2 hex
  have Wd : DgW inst r d x y t₀ t := ⟨hadm, hH, hWin, hent', W.h8⟩
  have hP := fun m => (fl_look r t l hev m).1
  have hC := fun m => (fl_look r t l hev m).2
  have hcx : cxAt r x y (t + 1) = cxAt r x y t := by unfold cxAt; rw [hP x, hP y]
  have hmvl : colAt r t l ∈ mvFam := by rw [hc]; decide
  obtain ⟨el, hel, hsl, -, -⟩ := hWt.2.2.2.1 l hmvl
  have hsub := fl_mv1_path inst r d hadm x y t₀ t ht Wd l hev hidle hc el hel hsl
  have hAP := hWt.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1
  have hAPM := hWt.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.1
  have hDP := hWt.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1
  have hD := (hH t ht le_rfl).2.2.2.2.1
  have h14 : 14 ≤ |r.posAt t x 0 - r.posAt t y 0| := (hH t ht le_rfl).2.2.1.2.2.2.2.2.1
  have hR7 : 7 ≤ radAt r x y t := by unfold radAt; linarith
  have hres : ∀ m, r.posAt t m ∈ res r t m := fun m => left_mem_segment ℝ _ _
  have hl2 : r.posAt t l 1 + 2 < lpY r x t₀ := by
    rcases (hD.2.2.2.1 l hc).1.2 with h | h <;> linarith [h.1]
  have side : ∀ w ∈ segment ℝ (r.posAt t l) !₂[cxAt r x y t + 3 * el, lpY r x t₀ + 1],
      0 < el * (w 0 - cxAt r x y t) := by
    intro w hw
    have h3 : 0 < el * ((!₂[cxAt r x y t + 3 * el, lpY r x t₀ + 1] : P) 0 - cxAt r x y t) := by
      rw [dg_v0]; rcases hel with rfl | rfl <;> norm_num
    exact lt_of_lt_of_le (lt_min hsl h3) (fl_seg (min_le_left _ _) (min_le_right _ _) hw)
  have hlow : ∀ w ∈ segment ℝ (r.posAt t l) !₂[cxAt r x y t + 3 * el, lpY r x t₀ + 1],
      r.posAt t l 1 ≤ w 1 := fun w hw => dg_seg_ge le_rfl (by rw [dg_v1]; linarith) hw
  -- the clearance for one aligner `i` whose path starts at `P0`
  have key : ∀ (i : Fin k) (P0 : P) (p : Fin k), i ≠ l →
      (colAt r t i = cAlign1 ∨ colAt r t i = cAlign1o) → (p = x ∨ p = y) →
      AlSideAt (P0 0) (cxAt r x y t) (colAt r t i) (r.posAt t p 0) → P0 ∈ res r t i →
      P0 1 + 5 < lpY r x t₀ →
      (∀ u sl σ, SelRecE r t₀ t i u → ERec r x y t₀ i sl u σ → P0 = eTgt r σ sl i) →
      (∀ z ∈ segment ℝ P0 !₂[(r.posAt t p 0 + cxAt r x y t) / 2, P0 1],
        2 ≤ dist z (r.posAt t l) ∧ (z = P0 ∨ 2 < dist z (r.posAt t l))) →
      ∀ z ∈ segment ℝ P0 !₂[(r.posAt t p 0 + cxAt r x y t) / 2, P0 1],
        ∀ q ∈ res r (t + 1) l, 2 ≤ dist z q ∧ ((z = P0 ∧ q = r.posAt t l) ∨ 2 < dist z q) := by
    intro i P0 p hil hci hp hside hP0res hP0h hP0e hB z hz q hq
    obtain ⟨u, hu, -, -⟩ := c2_height (win_selHist hWt) i hci
    obtain ⟨sl, σi, Ri⟩ := eq_rec W i u hu.1 hu.2.1 hu.2.2.1
    have hE := hP0e u sl σi hu Ri
    have hq' := hsub hq
    have hH1 : (!₂[(r.posAt t p 0 + cxAt r x y t) / 2, P0 1] : P) 1 = P0 1 := dg_v1 _ _
    rcases mh_hist W ht i hci u sl σi hu Ri l (Ne.symm hil) hc hidle el hel hsl p
        (by rw [← hE]; exact hside) with hh | ⟨hpe, hle⟩
    · rw [← hE] at hh
      have hz1 : z 1 = P0 1 := c2_seg_h rfl hH1 hz
      have hq1 := hlow q hq'
      have h2 : 2 < dist z q := by
        have hdy := fl_dy z q
        have : 2 < |z 1 - q 1| := by
          rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
        linarith
      exact ⟨h2.le, Or.inr h2⟩
    · rw [← hE] at hle
      have hR := eq_piv_R r x y t p hp
      have he2 : el * el = 1 := by rcases hel with rfl | rfl <;> norm_num
      have hv2 : (el * (r.posAt t p 0 - cxAt r x y t)) ^ 2 = radAt r x y t ^ 2 := by
        rw [mul_pow, show el ^ 2 = el * el by ring, he2, one_mul]; exact hR
      have hv : el * (r.posAt t p 0 - cxAt r x y t) = -radAt r x y t := by
        have h0 : (el * (r.posAt t p 0 - cxAt r x y t) + radAt r x y t) *
            (el * (r.posAt t p 0 - cxAt r x y t) - radAt r x y t) = 0 := by
          rw [show (el * (r.posAt t p 0 - cxAt r x y t) + radAt r x y t) *
              (el * (r.posAt t p 0 - cxAt r x y t) - radAt r x y t) =
            (el * (r.posAt t p 0 - cxAt r x y t)) ^ 2 - radAt r x y t ^ 2 by ring, hv2]; ring
        rcases mul_eq_zero.1 h0 with h | h
        · linarith
        · linarith
      have hH0 : el * ((!₂[(r.posAt t p 0 + cxAt r x y t) / 2, P0 1] : P) 0 - cxAt r x y t) =
          -radAt r x y t / 2 := by rw [dg_v0]; linarith
      have lside : ∀ w ∈ segment ℝ P0 !₂[(r.posAt t p 0 + cxAt r x y t) / 2, P0 1],
          el * (w 0 - cxAt r x y t) ≤ 0 := by
        intro w hw
        have := fl_seg (e := -el) (c := cxAt r x y t) (B := 0) (by linarith) (by linarith) hw
        linarith
      refine SegSeg.seg_pair_clear ?_ hB ?_ ?_ ?_ z hz q hq'
      · intro w hw
        obtain ⟨h1, h2⟩ := hDP l hc hidle el hel hsl i hil w hw P0 hP0res
        rw [dist_comm] at h1 h2
        refine ⟨h1, ?_⟩
        rcases h2 with ⟨h, -⟩ | h
        · exact Or.inl h
        · exact Or.inr h
      · intro w hw
        have h1 := side w hw
        have h2 := pm_dx hel w (!₂[(r.posAt t p 0 + cxAt r x y t) / 2, P0 1])
        rw [dist_comm]
        linarith
      · intro w hw
        have hw1 : w 1 = P0 1 := c2_seg_h rfl hH1 hw
        have hd := fl_dy (!₂[cxAt r x y t + 3 * el, lpY r x t₀ + 1] : P) w
        rw [dg_v1, hw1, abs_of_pos (by linarith)] at hd
        rw [dist_comm]; linarith
      · intro w hw w' hw' hww
        have h1 := lside w hw
        have h2 := side w' hw'
        rw [hww] at h1
        linarith
  refine ⟨?_, ?_⟩
  · intro i hil hci hid p hp hs z hz q hq
    rw [hC i] at hci hs
    rw [hP i, hP p, hcx] at hs hz
    rw [hP i, hP l]
    have hidt : (r.state t).phase i = .idle := by
      rw [← (PhaseCertArrExp.unch_of inst r d hadm t (Or.inl hev) i hil).2.2.1]; exact hid
    refine key i (r.posAt t i) p hil hci hp hs (hres i)
      (hD.2.1 i (hci.elim Or.inl (fun h => Or.inr (Or.inr h)))).1 ?_ ?_ z hz q hq
    · intro u sl σ hu Ri
      have Pl := eq_persist inst r d hadm i u hu hci
      exact (eq_path inst r d hadm i u t (colAt r t i) hci (eTgt r σ sl i) Ri.mv
        (fun w h1 h2 => Pl w h1 h2) t (by have := hu.2.1; omega) le_rfl).2.2
        (fun z hz => by rw [hidt] at hz; cases hz)
    · intro w hw
      obtain ⟨h1, h2⟩ := hAP i hci hidt p hp hs l (Ne.symm hil) w hw _ (hres l)
      refine ⟨h1, ?_⟩
      rcases h2 with ⟨h, -⟩ | h
      · exact Or.inl h
      · exact Or.inr h
  · intro i w hil hci hmv p hp hs z hz q hq
    rw [hC i] at hci hs
    rw [hP p, hcx] at hs hz
    rw [hP l]
    have hmt : (r.state t).phase i = .moving w := by
      rw [← (PhaseCertArrExp.unch_of inst r d hadm t (Or.inl hev) i hil).2.2.1]; exact hmv
    have hwres : w ∈ res r t i := by
      have : tgt r t i = w := by unfold tgt; rw [hmt]
      unfold res; rw [this]; exact right_mem_segment ℝ _ _
    refine key i w p hil hci hp hs hwres
      ((hD.2.1 i (hci.elim Or.inl (fun h => Or.inr (Or.inr h)))).2 w hmt) ?_ ?_ z hz q hq
    · intro u sl σ hu Ri
      have Pl := eq_persist inst r d hadm i u hu hci
      exact (eq_path inst r d hadm i u t (colAt r t i) hci (eTgt r σ sl i) Ri.mv
        (fun w h1 h2 => Pl w h1 h2) t (by have := hu.2.1; omega) le_rfl).2.1 w hmt
    · intro v hv
      obtain ⟨h1, h2⟩ := hAPM i w hci hmt p hp hs l (Ne.symm hil) v hv _ (hres l)
      refine ⟨h1, ?_⟩
      rcases h2 with ⟨h, -⟩ | h
      · exact Or.inl h
      · exact Or.inr h

/-- **C3**: an idle *Look* of a `move1` robot: the dodger part is `fl_mv1_fld` (PROVED), the
aligner part `flc_mv1_al` (PROVED). -/
theorem flc_mv1 (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k)
    (x y : Fin k) (t₀ t : ℕ) (hxy : ({x, y} : Finset (Fin k)) = {a, b}) (ht : t₀ ≤ t)
    (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hinv : ∀ s ≤ t + 1, Inv r s)
    (hent : Entrants r {a, b} (t + 1)) (hno : NoEntryRule r {a, b} t)
    (hX : ExpNoDodge r x y (t + 1)) (hA : ArrInv r x y t₀ (t + 1))
    (l : Fin k) (hev : r.ev t = .look l) (hidle : (r.state t).phase l = .idle)
    (hc : colAt r t l = cMv1) :
    FLA r x y t l ∧ FLD r x y t₀ t l := by
  have hent' : Entrants r {x, y} (t + 1) := by rw [hxy]; exact hent
  have W := PhaseCertArrStepWinOff.wo_W hadm hH hWin hent' hX hA
  exact ⟨flc_mv1_al k inst hk hinj hfat r d hadm a b x y t₀ t hxy ht hH hWin hinv hent hno hX hA
    l hev hidle hc, fl_mv1_fld inst r d hadm x y t₀ t ht W (hWin t ht le_rfl) l hev hidle hc⟩

open PhaseCertArrLook PrefreeGeo in
/-- **C1, equal line, case `g = h`**: a fresh selector `l` at height `h` and an aligner `i` whose
last executed selection is at level `h` and which is still at height `h`.  `i` stands at its
selection point (`hs_seg`), `l` has stood at its point since `t₀` (`hs_left`, `OffStill`), so at
`i`'s selecting *Look* both are on line `h`; `l` does not dodge (`ln_dodge_lt`), and `ln_two` (`l`
aligning) puts `i` at least `R` out on a side `s`, with output `align1`, and `l`'s new reservation on side
`-s`.  `i` is not idle; its half-window path stays `R / 2` out on side `s`. -/
theorem c1_eq (k : ℕ) (inst : PlaneInstance k)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k)
    (x y : Fin k) (t₀ t : ℕ) (hxy : ({x, y} : Finset (Fin k)) = {a, b}) (ht : t₀ ≤ t)
    (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hinv : ∀ s ≤ t + 1, Inv r s)
    (hent : Entrants r {a, b} (t + 1))
    (hA : ArrInv r x y t₀ (t + 1))
    (l : Fin k) (hev : r.ev t = .look l)
    (hc : colAt r t l = cOff ∨ colAt r t l = cMid) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (htg : tgt r (t + 1) l = (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).2)
    (hout : (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).1 ∈
      ({cAlign1, cMv1, cAlign1o} : Finset Col))
    (i : Fin k) (v : ℕ) (hil : i ≠ l) (hci : colAt r t i = cAlign1 ∨ colAt r t i = cAlign1o)
    (hv : SelRecE r t₀ t i v) (hg : r.posAt v i 1 = r.posAt t l 1)
    (hgt : r.posAt t i 1 = r.posAt t l 1) :
    ((r.state (t + 1)).phase i = .idle → ∀ p, (p = x ∨ p = y) →
      AlSideAt (r.posAt (t + 1) i 0) (cxAt r x y (t + 1)) (colAt r (t + 1) i)
        (r.posAt (t + 1) p 0) →
      ∀ z ∈ segment ℝ (r.posAt (t + 1) i)
          !₂[(r.posAt (t + 1) p 0 + cxAt r x y (t + 1)) / 2, r.posAt (t + 1) i 1],
        ∀ q ∈ res r (t + 1) l, 2 ≤ dist z q ∧
          ((z = r.posAt (t + 1) i ∧ q = r.posAt (t + 1) l) ∨ 2 < dist z q)) ∧
    (∀ w : P, (r.state (t + 1)).phase i = .moving w → ∀ p, (p = x ∨ p = y) →
      AlSideAt (w 0) (cxAt r x y (t + 1)) (colAt r (t + 1) i) (r.posAt (t + 1) p 0) →
      ∀ z ∈ segment ℝ w !₂[(r.posAt (t + 1) p 0 + cxAt r x y (t + 1)) / 2, w 1],
        ∀ q ∈ res r (t + 1) l, 2 ≤ dist z q ∧
          ((z = w ∧ q = r.posAt (t + 1) l) ∨ 2 < dist z q)) := by
  have hent' : Entrants r {x, y} (t + 1) := by rw [hxy]; exact hent
  have W : AlW inst r d x y t₀ t := by
    refine PhaseCertArrLook.al_mk hadm hH hWin hent' (fun s h0 hs hex => ?_)
      (fun s hs => hinv s (by omega))
    rcases Nat.lt_or_ge t s with h | h
    · obtain rfl : s = t + 1 := by omega
      exact hA.2.2.2.1.2.2.2.2.2.2.2 hex
    · obtain ⟨-, -, -, -, hD, -⟩ := hH s h0 h
      exact hD.2.2.2.2.2.2.2 hex
  have hS := win_selHist (hWin t ht le_rfl)
  have hlk : ∀ m, r.posAt (t + 1) m = r.posAt t m ∧ colAt r (t + 1) m = colAt r t m :=
    fun m => fl_look r t l hev m
  have hwi : colAt r t i ∈ waitingCol := by rcases hci with h | h <;> rw [h] <;> decide
  -- `i` is not idle at `t + 1`
  have hnid : (r.state (t + 1)).phase i ≠ .idle := by
    intro hid
    have hid' : (r.state t).phase i = .idle := by
      rw [← (PhaseCertArrExp.unch_of inst r d hadm t (Or.inl hev) i hil).2.2.1]; exact hid
    have := (hS.1 i v hwi hv).2.2.2 (Or.inl fun z hz => by rw [hid'] at hz; cases hz)
    linarith
  refine ⟨fun hid => absurd hid hnid, ?_⟩
  -- the record of `i`
  have hvt := hv.2.1
  obtain ⟨si, σi, Ri⟩ := eq_rec W i v hv.1 hvt hv.2.2.1
  have hsiv := Ri.hlt
  have Pi := eq_persist inst r d hadm i v hv hci
  have PathI := eq_path inst r d hadm i v (t + 1) (colAt r t i) hci (eTgt r σi si i) Ri.mv
    (fun w h1 h2 => by
      rcases Nat.lt_or_ge t w with h | h
      · obtain rfl : w = t + 1 := by omega
        exact (hlk i).2
      · exact Pi w h1 h)
  have hTi := eq_tgt_xy r Ri.hσ si i
  have hgi : r.posAt si i 1 = r.posAt t l 1 := by rw [← Ri.still v hsiv.le le_rfl]; exact hg
  have hit : r.posAt t i = r.posAt si i := by
    have hs := (PathI t (by omega) (by omega)).1
    rw [Ri.pos1] at hs
    exact (hs_seg hTi.1 hs).2.2 (by rw [hgt, hgi])
  -- heights of `i` since `t₀`
  have hout_i : (gRule σi (r.posAt si i) (colAt r si i) (viewAt r si i)).1 = cAlign1 ∨
      (gRule σi (r.posAt si i) (colAt r si i) (viewAt r si i)).1 = cAlign1o := by
    have e : (gRule σi (r.posAt si i) (colAt r si i) (viewAt r si i)).1 = colAt r (v + 1) i := by
      rw [gRule_eq]; exact congrArg Prod.fst Ri.rule
    rw [e]; exact Ri.out
  have Hold := eq_hold W si Ri.h0 (by omega) i Ri.om σi Ri.hσ hout_i
  have hg8 := Ri.high
  have hiH : ∀ w, t₀ ≤ w → w ≤ t →
      r.posAt si i 1 ≤ r.posAt w i 1 ∧ r.posAt w i 1 + 2 < lpY r x t₀ := by
    intro w h1 h2
    have key : r.posAt si i 1 ≤ r.posAt w i 1 ∧ r.posAt w i 1 ≤ r.posAt si i 1 + 3 := by
      rcases le_or_gt w v with h | h
      · rcases le_or_gt w si with h' | h'
        · rw [Hold w h1 h']; constructor <;> linarith
        · rw [Ri.still w h'.le h]; constructor <;> linarith
      · have hs := (PathI w (by omega) (by omega)).1
        rw [Ri.pos1] at hs
        obtain ⟨a1, a2, -⟩ := hs_seg hTi.1 hs
        exact ⟨a1, a2⟩
    exact ⟨key.1, by linarith [key.2]⟩
  -- `l` has stood at its point since `t₀`
  have hPt := (hH t ht le_rfl).2.2.1
  have hlx : l ≠ x := by
    intro h; have := hPt.1; rw [← h] at this
    rcases hc with h' | h' <;> rw [h'] at this <;> exact absurd this (by decide)
  have hly : l ≠ y := by
    intro h; have := hPt.2.1; rw [← h] at this
    rcases hc with h' | h' <;> rw [h'] at this <;> exact absurd this (by decide)
  have hoff : ∀ w, t₀ ≤ w → w ≤ t → colAt r w l = cOff ∨ colAt r w l = cMid := by
    by_contra hn
    push Not at hn
    obtain ⟨w, hw0, hwt, hw1, hw2⟩ := hn
    have := hs_left W l i hlx hly t ht le_rfl hc (r.posAt si i 1) hiH w hw0 hwt
      (fun h => h.elim hw1 hw2)
    linarith
  have hOS : ∀ w, t₀ ≤ w → w ≤ t → r.posAt w l = r.posAt t₀ l := fun w h1 h2 =>
    (W.win w h1 h2).2.2.2.2.2.2.2.2.1 l (fun u hu1 hu2 => hoff u hu1 (hu2.trans h2))
  have hls : r.posAt si l = r.posAt t l := by
    rw [hOS si Ri.h0 (by omega), hOS t ht le_rfl]
  -- centre and radius
  have hcolt : colAt r t i ∈ dodgeFam := by rcases hci with h | h <;> rw [h] <;> decide
  have PFi : ∀ w, si < w → w ≤ t + 1 → AlPF r x y w := by
    intro w h1 h2
    rcases le_or_gt w v with h | h
    · exact Ri.pf w h1 h
    · refine W.h8 w (by have := Ri.h0; omega) h2 ⟨i, ?_⟩
      have : colAt r w i = colAt r t i := by
        rcases Nat.lt_or_ge t w with h' | h'
        · obtain rfl : w = t + 1 := by omega
          exact (hlk i).2
        · exact Pi w h h'
      rw [this]; exact hcolt
  have Ci := eq_cxc inst r d hadm x y si (t + 1) PFi
  set c := cxAt r x y (t + 1) with hcdef
  set R := radAt r x y (t + 1) with hRdef
  have hcs := (Ci si le_rfl (by omega)).1
  have hrs := (Ci si le_rfl (by omega)).2
  have hct := (Ci t (by omega) (by omega)).1
  have hrt := (Ci t (by omega) (by omega)).2
  have hRge : 7 ≤ R := by
    have := al_rad W si Ri.h0 (by omega); rw [hrs] at this; exact this
  -- the view of `l` at `t`
  have hb : (bRule (flipX σ (r.posAt t l)) (colAt r t l) (flipO σ (viewAt r t l))).1 ∈
      dodgeFam := by
    have h : (bRule (flipX σ (r.posAt t l)) (colAt r t l) (flipO σ (viewAt r t l))).1 ∈
        ({cAlign1, cMv1, cAlign1o} : Finset Col) := hout
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h <;> rw [h] <;> decide
  obtain ⟨hT, hlow, hsec, hr⟩ := al_off _ _ _ hc hb
  obtain ⟨-, hcxv, -⟩ := al_view W t ht le_rfl l hσ hT
  have htg' : tgt r (t + 1) l =
      flipX σ (bRule (flipX σ (r.posAt t l)) (colAt r t l) (flipO σ (viewAt r t l))).2 := htg
  have hss := sq_sigma hσ
  -- the side `s` of `i`; `l`'s reservation is on side `-s`
  have key : colAt r (v + 1) i = cAlign1 ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      R ≤ s * (r.posAt si i 0 - c) ∧ 0 ≤ -s * (r.posAt t l 0 - c) ∧
      0 ≤ -s * (tgt r (t + 1) l 0 - c) := by
    obtain ⟨e1, z1, Si⟩ := er_sel W Ri (by omega)
    rcases hr with ⟨-, hrule⟩ | ⟨-, -, hrule⟩
    · -- `l` dodges: excluded by the selection of `i`
      exact (ln_dodge_lt W i l hil.symm si t Ri.h0 (by omega) le_rfl Si hc σ hσ
        (by rw [gRule_eq]; exact congrArg Prod.fst hrule) hls (by rw [hls, hgi])
        (fun w a b => PFi w a (by omega))).elim
    · -- `l` aligns
      obtain ⟨e2, Sl⟩ := ln_sel W t ht le_rfl l hc σ hσ (by
        rw [gRule_eq]
        rcases hrule with h | h
        · exact Or.inl (congrArg Prod.fst h)
        · exact Or.inr (congrArg Prod.fst h))
      obtain ⟨o1, -, e, he, hiR, hlR⟩ := ln_two W i l hil si t Ri.h0 (by omega) ht le_rfl hc Si Sl
        (er_act Ri t (by omega) (fun _ => by rcases hci with h | h <;> rw [h] <;> decide)) hgi hit
        hls c R hcs hct hrt
      refine ⟨o1, e, he, hiR, by linarith, ?_⟩
      have hA := al_align_pm (flipX σ (r.posAt t l)) (flipO σ (viewAt r t l))
      obtain ⟨u1, u2⟩ := al_up (flipX σ (r.posAt t l)) (flipO σ (viewAt r t l)) _ hA
      rw [flip_apply0] at u1 u2
      have hsh := al_shift hσ hA u1 u2
      have hT0 : |tgt r (t + 1) l 0 - r.posAt t l 0| ≤ 5 / 4 := by
        rw [htg']
        rcases hrule with h | h <;> rw [h, flip_apply0] <;> exact hsh
      have := abs_le.1 hT0
      rcases he with rfl | rfl <;> linarith [this.1, this.2]
  obtain ⟨o1, s, hs, hiR, hlq, hTq⟩ := key
  have hcit : colAt r t i = cAlign1 := by rw [← Pi (v + 1) (by omega) (by omega)]; exact o1
  have hci1 : colAt r (t + 1) i = cAlign1 := (hlk i).2.trans hcit
  intro w hmw p hp hside z hz q hq
  have hw := (PathI (t + 1) (by omega) le_rfl).2.1 w hmw
  subst hw
  rw [hci1] at hside
  have hiT : R - 5 / 4 ≤ s * (eTgt r σi si i 0 - c) := by
    have := abs_le.1 hTi.2; rcases hs with rfl | rfl <;> linarith [this.1, this.2]
  have hpR : s * (r.posAt (t + 1) p 0 - c) = R :=
    eq_side_R hs (by linarith) (by linarith) (eq_piv_R r x y (t + 1) p hp) hside
  have hzs : R / 2 ≤ s * (z 0 - c) := by
    refine fl_seg (by linarith) ?_ hz
    rw [PhaseCertArrDodge.dg_v0]; linarith
  have hqs : 0 ≤ -s * (q 0 - c) := by
    unfold res at hq
    rw [(hlk l).1] at hq
    exact fl_seg hlq hTq hq
  have hd := pc_abs_x z q
  have h2 : 2 < |z 0 - q 0| := by
    rcases hs with rfl | rfl
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
  exact ⟨by linarith, Or.inr (by linarith)⟩

/-- A horizontal-type segment every point of which is at least `2` off `c0` in `x`, starting on
side `e`, stays at least `2` out on side `e`. -/
theorem c1u_side {A B : P} {c0 e : ℝ} (he : e = 1 ∨ e = -1) (hA : 2 ≤ e * (A 0 - c0))
    (h : ∀ z ∈ segment ℝ A B, 2 ≤ |z 0 - c0|) : ∀ z ∈ segment ℝ A B, 2 ≤ e * (z 0 - c0) := by
  have hB : 2 ≤ e * (B 0 - c0) := by
    by_contra hn
    push Not at hn
    have hB2 := h B (right_mem_segment ℝ A B)
    have hBn : e * (B 0 - c0) ≤ -2 := by
      rcases le_abs'.1 hB2 with h' | h' <;> rcases he with rfl | rfl <;> linarith
    have hpos : 0 < e * (A 0 - c0) - e * (B 0 - c0) := by linarith
    set τ := e * (A 0 - c0) / (e * (A 0 - c0) - e * (B 0 - c0)) with hτ
    have hτ0 : 0 ≤ τ := div_nonneg (by linarith) hpos.le
    have hτ1 : τ ≤ 1 := (div_le_one hpos).2 (by linarith)
    have hmem : A + τ • (B - A) ∈ segment ℝ A B := by
      rw [segment_eq_image']; exact ⟨τ, ⟨hτ0, hτ1⟩, rfl⟩
    have hz := h _ hmem
    rw [PrefreeGeo.al_par] at hz
    have hm : τ * (e * (A 0 - c0) - e * (B 0 - c0)) = e * (A 0 - c0) := by
      rw [hτ]; exact div_mul_cancel₀ _ hpos.ne'
    have h0 : e * (A 0 + τ * (B 0 - A 0) - c0) = 0 := by linear_combination -hm
    have h00 : A 0 + τ * (B 0 - A 0) - c0 = 0 := by
      rcases he with rfl | rfl <;> linarith
    rw [h00, abs_zero] at hz; norm_num at hz
  intro z hz
  exact fl_seg hA hB hz

open PrefreeGeo in
theorem c1u_hd {a b : P} (h : a 1 = b 1) : dist a b = |a 0 - b 0| := by
  have h2 := pc_dist_sq a b
  rw [h, sub_self] at h2
  have : dist a b ^ 2 = |a 0 - b 0| ^ 2 := by rw [h2, sq_abs]; ring
  exact (pow_left_inj₀ dist_nonneg (abs_nonneg _) (by norm_num)).1 this

open PhaseCertArrLook PrefreeGeo in
/-- **C1, equal line, case `g + 3 = h`, idle aligner**: a fresh selector `l` at height `h` and an
idle aligner `i` whose last executed selection is at level `h - 3`, so `i` stands on `l`'s line.
`AlignPath` at `t` keeps `i`'s path at least `2` from `l` (and from every other robot) at height
`h`, so the path lies on one side `e` of `l` (`c1u_side`).  If `l`'s leg leans away from side `e`,
the `x` gap is at least `2`.  If it leans to side `e`, the nearest line-mate `f` of `l` towards `i`
is seen (`al_line`); `f = i` contradicts `NoMoving` (aligning `l`) or `NoMovingSide` (dodging `l`,
whose lean is outward), and otherwise the path lies `2` beyond `f`, so at least `4` from `l`. -/
theorem c1_up_idle (k : ℕ) (inst : PlaneInstance k)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k)
    (x y : Fin k) (t₀ t : ℕ) (hxy : ({x, y} : Finset (Fin k)) = {a, b}) (ht : t₀ ≤ t)
    (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hinv : ∀ s ≤ t + 1, Inv r s)
    (hent : Entrants r {a, b} (t + 1))
    (hA : ArrInv r x y t₀ (t + 1))
    (l : Fin k) (hev : r.ev t = .look l)
    (hc : colAt r t l = cOff ∨ colAt r t l = cMid) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (htg : tgt r (t + 1) l = (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).2)
    (hout : (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).1 ∈
      ({cAlign1, cMv1, cAlign1o} : Finset Col))
    (i : Fin k) (v : ℕ) (hil : i ≠ l) (hci : colAt r t i = cAlign1 ∨ colAt r t i = cAlign1o)
    (hv : SelRecE r t₀ t i v) (hg3 : r.posAt v i 1 + 3 = r.posAt t l 1) :
    (r.state (t + 1)).phase i = .idle → ∀ p, (p = x ∨ p = y) →
      AlSideAt (r.posAt (t + 1) i 0) (cxAt r x y (t + 1)) (colAt r (t + 1) i)
        (r.posAt (t + 1) p 0) →
      ∀ z ∈ segment ℝ (r.posAt (t + 1) i)
          !₂[(r.posAt (t + 1) p 0 + cxAt r x y (t + 1)) / 2, r.posAt (t + 1) i 1],
        ∀ q ∈ res r (t + 1) l, 2 ≤ dist z q ∧
          ((z = r.posAt (t + 1) i ∧ q = r.posAt (t + 1) l) ∨ 2 < dist z q) := by
  have hent' : Entrants r {x, y} (t + 1) := by rw [hxy]; exact hent
  have W : AlW inst r d x y t₀ t := by
    refine PhaseCertArrLook.al_mk hadm hH hWin hent' (fun s h0 hs hex => ?_)
      (fun s hs => hinv s (by omega))
    rcases Nat.lt_or_ge t s with h | h
    · obtain rfl : s = t + 1 := by omega
      exact hA.2.2.2.1.2.2.2.2.2.2.2 hex
    · obtain ⟨-, -, -, -, hD, -⟩ := hH s h0 h
      exact hD.2.2.2.2.2.2.2 hex
  have hS := win_selHist (hWin t ht le_rfl)
  have hlk : ∀ m, r.posAt (t + 1) m = r.posAt t m ∧ colAt r (t + 1) m = colAt r t m :=
    fun m => fl_look r t l hev m
  have hwi : colAt r t i ∈ waitingCol := by rcases hci with h | h <;> rw [h] <;> decide
  have habs : ∀ e' : ℝ, (e' = 1 ∨ e' = -1) → ∀ a : ℝ, e' * a ≤ |a| := by
    intro e' he' a; rcases he' with rfl | rfl
    · linarith [le_abs_self a]
    · linarith [neg_le_abs a]
  intro hid p hp hside z hz q hq
  have hid' : (r.state t).phase i = .idle := by
    rw [← (PhaseCertArrExp.unch_of inst r d hadm t (Or.inl hev) i hil).2.2.1]; exact hid
  have hih : r.posAt t i 1 = r.posAt t l 1 := by
    have := (hS.1 i v hwi hv).2.2.2 (Or.inl fun z hz => by rw [hid'] at hz; cases hz)
    linarith
  rw [(hlk i).1, (hlk i).2, (hlk p).1, fl_cx r t l hev x y] at hside
  rw [(hlk i).1, (hlk p).1, fl_cx r t l hev x y] at hz
  rw [(hlk i).1, (hlk l).1]
  have hq' : q ∈ segment ℝ (r.posAt t l) (tgt r (t + 1) l) := by
    unfold res at hq; rwa [(hlk l).1] at hq
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨-, hAP, -⟩, -⟩ := hWin t ht le_rfl
  have hZ : ∀ j, j ≠ i → ∀ z ∈ segment ℝ (r.posAt t i)
      !₂[(r.posAt t p 0 + cxAt r x y t) / 2, r.posAt t i 1],
      2 ≤ dist z (r.posAt t j) ∧ ((z = r.posAt t i ∧ r.posAt t j = r.posAt t j) ∨
        2 < dist z (r.posAt t j)) :=
    fun j hj z hz => hAP i hci hid' p hp hside j hj z hz _ (left_mem_segment ℝ _ _)
  have hzh : ∀ z ∈ segment ℝ (r.posAt t i) !₂[(r.posAt t p 0 + cxAt r x y t) / 2,
      r.posAt t i 1], z 1 = r.posAt t l 1 := fun z hz =>
    c2_seg_h hih (by rw [PhaseCertArrDodge.dg_v1, hih]) hz
  -- the side `e` of `i` with respect to `l`
  have hsep_il := W.sep t le_rfl i l hil
  rw [c1u_hd hih] at hsep_il
  have hne : r.posAt t i 0 ≠ r.posAt t l 0 := by
    intro h; rw [h, sub_self, abs_zero] at hsep_il; norm_num at hsep_il
  obtain ⟨e, he, hie⟩ := al_side hne
  have hie2 : 2 ≤ e * (r.posAt t i 0 - r.posAt t l 0) := by
    rcases he with rfl | rfl
    · rw [abs_of_pos (by linarith)] at hsep_il; linarith
    · rw [abs_of_neg (by linarith)] at hsep_il; linarith
  have hpathL := c1u_side he hie2 (fun z hz => by
    have := (hZ l (Ne.symm hil) z hz).1; rwa [c1u_hd (hzh z hz)] at this) z hz
  -- the view of `l` at `t`
  have hb : (bRule (flipX σ (r.posAt t l)) (colAt r t l) (flipO σ (viewAt r t l))).1 ∈
      dodgeFam := by
    have h : (bRule (flipX σ (r.posAt t l)) (colAt r t l) (flipO σ (viewAt r t l))).1 ∈
        ({cAlign1, cMv1, cAlign1o} : Finset Col) := hout
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h <;> rw [h] <;> decide
  obtain ⟨hT, -, hsec, hr⟩ := al_off _ _ _ hc hb
  obtain ⟨-, hcxv, -⟩ := al_view W t ht le_rfl l hσ hT
  have htg' : tgt r (t + 1) l =
      flipX σ (bRule (flipX σ (r.posAt t l)) (colAt r t l) (flipO σ (viewAt r t l))).2 := htg
  have hss := sq_sigma hσ
  have hfx : flipX σ (r.posAt t l) 0 = σ * r.posAt t l 0 := flip_apply0 σ _
  have hcolm : colAt r t i ∈ movingS := by rcases hci with h | h <;> rw [h] <;> decide
  -- shift of the leg, and `i` unseen when the leg leans towards it
  have key : |tgt r (t + 1) l 0 - r.posAt t l 0| ≤ 5 / 4 ∧
      (0 < e * (tgt r (t + 1) l 0 - r.posAt t l 0) → ¬ SeesFatBoundary (r.posAt t) l i) := by
    rcases hr with ⟨hD, hrule⟩ | ⟨hAS, -, hrule⟩
    · have hsg : sgn (flipX σ (r.posAt t l) 0 - cx (flipO σ (viewAt r t l))) ≠ 0 := hD.1
      have hlc : r.posAt t l 0 ≠ cxAt r x y t := by
        intro h; apply hsg; rw [hcxv, hfx, h, sub_self]; simp [sgn]
      obtain ⟨sl, hsl, hlsl⟩ := al_side hlc
      have hsgn := al_sgn hσ hsl hlsl
      have hT' : σ * sl = 1 ∨ σ * sl = -1 := al_pm hσ hsl
      obtain ⟨u1, u2⟩ := UpAngleFeas.upDest'_shift (flipX σ (r.posAt t l))
        (flipO σ (viewAt r t l)) hT'
      rw [hfx] at u1 u2
      have hcx' : cx (flipO σ (viewAt r t l)) = σ * cxAt r x y t := hcxv
      have htg0 : tgt r (t + 1) l 0 =
          σ * upDest' (flipX σ (r.posAt t l)) (flipO σ (viewAt r t l)) (σ * sl) 3 0 := by
        rw [htg', hrule, flip_apply0, hfx, hcx', hsgn]
      rw [htg0]
      set D := upDest' (flipX σ (r.posAt t l)) (flipO σ (viewAt r t l)) (σ * sl) 3 0
      refine ⟨al_shift hσ hT' u1 u2, fun hpos hsee => ?_⟩
      have hs0 : 0 ≤ sl * (σ * D - r.posAt t l 0) := by
        have e1 : sl * (σ * D - r.posAt t l 0) = σ * sl * (D - σ * r.posAt t l 0) := by
          linear_combination (sl * r.posAt t l 0) * hss
        rw [e1]; exact u1
      have hmem := al_mem r t l σ i (Or.inr hsee)
      have hm := hD.2.2.2.2 _ hmem hcolm
      dsimp only at hm
      rw [hfx, hcx', hsgn, flip_apply0] at hm
      apply hm
      have e2 : σ * sl * (σ * r.posAt t i 0 - σ * cxAt r x y t) =
          sl * (r.posAt t i 0 - cxAt r x y t) := by
        linear_combination (sl * (r.posAt t i 0 - cxAt r x y t)) * hss
      rw [e2]
      rcases he with rfl | rfl <;> rcases hsl with rfl | rfl <;> linarith
    · have hA' := al_align_pm (flipX σ (r.posAt t l)) (flipO σ (viewAt r t l))
      obtain ⟨u1, u2⟩ := al_up (flipX σ (r.posAt t l)) (flipO σ (viewAt r t l)) _ hA'
      rw [flip_apply0] at u1 u2
      have hsh := al_shift hσ hA' u1 u2
      refine ⟨?_, fun _ hsee => ?_⟩
      · rw [htg']
        rcases hrule with h | h <;> rw [h, flip_apply0] <;> exact hsh
      · exact hAS.1 _ (al_mem r t l σ i (Or.inr hsee)) hcolm
  obtain ⟨hshift, hnosee⟩ := key
  have hT3 := (c1_view _ _ _ hc σ hout).2.2.2
  have hT3' : tgt r (t + 1) l 1 = r.posAt t l 1 + 3 := by rw [htg]; exact hT3
  obtain ⟨hq1, -, hqeq⟩ := hs_seg hT3' hq'
  have hzq1 := hzh z hz
  have hdx := pc_abs_x z q
  have hdsq := pc_dist_sq z q
  by_cases hpos : 0 < e * (tgt r (t + 1) l 0 - r.posAt t l 0)
  · -- the leg leans towards `i`: the path is `4` out
    have hz4 : 4 ≤ e * (z 0 - r.posAt t l 0) := by
      obtain ⟨f, hfl, hsf, hfy, hf0, hle⟩ := al_line (r.posAt t) (W.sep t le_rfl) l he
        (eq_hno W t ht le_rfl l hσ hT hsec hc) i hil hih hie
      by_cases hfi : f = i
      · subst hfi; exact absurd hsf (hnosee hpos)
      · have hsfl := W.sep t le_rfl f l hfl
        rw [c1u_hd hfy] at hsfl
        have hfd : 2 ≤ e * (r.posAt t f 0 - r.posAt t l 0) := by
          rcases he with rfl | rfl
          · rw [abs_of_pos (by linarith)] at hsfl; linarith
          · rw [abs_of_neg (by linarith)] at hsfl; linarith
        have hsif := W.sep t le_rfl i f (Ne.symm hfi)
        rw [c1u_hd (by rw [hih, hfy])] at hsif
        have hif : 2 ≤ e * (r.posAt t i 0 - r.posAt t f 0) := by
          have e3 : e * (r.posAt t i 0 - r.posAt t f 0) = e * (r.posAt t i 0 - r.posAt t l 0) -
              e * (r.posAt t f 0 - r.posAt t l 0) := by ring
          have hnn : 0 ≤ e * (r.posAt t i 0 - r.posAt t f 0) := by rw [e3]; linarith
          rcases he with rfl | rfl
          · rw [abs_of_nonneg (by linarith)] at hsif; linarith
          · rw [abs_of_nonpos (by linarith)] at hsif; linarith
        have := c1u_side he hif (fun z hz => by
          have := (hZ f hfi z hz).1; rwa [c1u_hd (by rw [hzh z hz, hfy])] at this) z hz
        linarith
    have hq5 : -(5 / 4) ≤ -e * (q 0 - r.posAt t l 0) := by
      refine fl_seg (by norm_num) ?_ hq'
      have := habs e he (tgt r (t + 1) l 0 - r.posAt t l 0)
      linarith
    have h2 : 2 < |z 0 - q 0| := by
      have := habs e he (z 0 - q 0); linarith
    exact ⟨by linarith, Or.inr (by linarith)⟩
  · have hq0 : 0 ≤ -e * (q 0 - r.posAt t l 0) := by
      refine fl_seg (by simp) ?_ hq'
      push Not at hpos; linarith
    have h2 : 2 ≤ |z 0 - q 0| := by
      have := habs e he (z 0 - q 0); linarith
    have hd2 : 2 ≤ dist z q := le_trans h2 hdx
    by_cases hqh : q 1 = r.posAt t l 1
    · have hql := hqeq hqh
      subst hql
      obtain ⟨-, h⟩ := hZ l (Ne.symm hil) z hz
      refine ⟨hd2, ?_⟩
      rcases h with ⟨h1, -⟩ | h
      · exact Or.inl ⟨h1, rfl⟩
      · exact Or.inr h
    · have hlt : z 1 < q 1 := by rw [hzq1]; exact lt_of_le_of_ne hq1 (Ne.symm hqh)
      have h4 : 4 ≤ (z 0 - q 0) ^ 2 := by
        have := sq_abs (z 0 - q 0); nlinarith [abs_nonneg (z 0 - q 0)]
      have h5 : 0 < (z 1 - q 1) ^ 2 := by nlinarith
      exact ⟨hd2, Or.inr ((SegSeg.sq_two_lt dist_nonneg).2 (by linarith))⟩

open PhaseCertArrLook in
/-- The arranged window restricted to an earlier time. -/
theorem lp_mono {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (m : ℕ)
    (hm : m ≤ t) : AlW inst r d x y t₀ m :=
  ⟨W.adm, fun s h1 h2 => W.arr s h1 (h2.trans hm), fun s h1 h2 => W.win s h1 (h2.trans hm),
    fun s h1 => W.ent s (by omega), fun s h1 h2 => W.h8 s h1 (by omega),
    fun s h1 => W.sep s (h1.trans hm), fun s h1 => W.inv s (h1.trans hm),
    fun s h1 h2 => W.al s h1 (h2.trans hm)⟩

theorem lp_wait : ∀ c : Col, c ∈ waitingCol →
    c = cOff ∨ c = cMid ∨ c = cAlign1 ∨ c = cAlign1o ∨ c = cAlign2 := by decide

open PhaseCertArrLook in
/-- A robot of `waitingCol` has shown only colours of `waitingCol` since `t₀`. -/
theorem lp_back {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (l : Fin k)
    (hlx : l ≠ x) (hly : l ≠ y) (hw : colAt r t l ∈ waitingCol) (w : ℕ) (h0 : t₀ ≤ w)
    (h1 : w ≤ t) : colAt r w l ∈ waitingCol := by
  have hR := ((W.arr w h0 h1).2.2.2.1).1 l hlx hly
  by_cases hS : colAt r w l ∈ hsS
  · exfalso
    have := hs_stay inst r d W.adm w l hS t h1
    rcases lp_wait _ hw with h | h | h | h | h <;> rw [h] at this <;> exact absurd this (by decide)
  · by_cases ho : colAt r w l = cOff ∨ colAt r w l = cMid
    · rcases ho with h | h <;> rw [h] <;> decide
    · rcases hs_cover _ hR hS ho with h | h | h <;> rw [h] <;> decide

open PhaseCertArrLook in
/-- A robot of `waitingCol` has a last executed selection, or has shown only `off`/`mid` and stood
at its point since `t₀`. -/
theorem lp_rec {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (l : Fin k)
    (hlx : l ≠ x) (hly : l ≠ y) (hw : colAt r t l ∈ waitingCol) :
    (∃ u, SelRecE r t₀ t l u) ∨
      ((∀ w, t₀ ≤ w → w ≤ t → colAt r w l = cOff ∨ colAt r w l = cMid) ∧
        ∀ w, t₀ ≤ w → w ≤ t → r.posAt w l = r.posAt t l) := by
  by_cases hoff : ∀ w, t₀ ≤ w → w ≤ t → colAt r w l = cOff ∨ colAt r w l = cMid
  · right
    refine ⟨hoff, fun w h1 h2 => ?_⟩
    have hOS : ∀ w, t₀ ≤ w → w ≤ t → r.posAt w l = r.posAt t₀ l := fun w h1 h2 =>
      (W.win w h1 h2).2.2.2.2.2.2.2.2.1 l (fun v hv1 hv2 => hoff v hv1 (hv2.trans h2))
    rw [hOS w h1 h2, hOS t (h1.trans h2) le_rfl]
  · left
    push Not at hoff
    obtain ⟨w, h0, h1, h2, h3⟩ := hoff
    have hb := lp_back W l hlx hly hw w h0 h1
    obtain ⟨u, hu⟩ := (win_selHist (W.win w h0 h1)).2.1 l (by
      rcases lp_wait _ hb with h | h | h | h | h
      · exact absurd h h2
      · exact absurd h h3
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h))
    exact hs_last u hu.1 (lt_of_lt_of_le hu.2.1 h1) hu.2.2.1

open PhaseCertArrLook in
/-- The selecting output of a record, as a rule output. -/
theorem lp_out {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {x y : Fin k}
    {t₀ : ℕ} {l : Fin k} {sl u : ℕ} {σl : ℝ} (Rl : ERec r x y t₀ l sl u σl) :
    (gRule σl (r.posAt sl l) (colAt r sl l) (viewAt r sl l)).1 = cAlign1 ∨
      (gRule σl (r.posAt sl l) (colAt r sl l) (viewAt r sl l)).1 = cAlign1o := by
  have e : (gRule σl (r.posAt sl l) (colAt r sl l) (viewAt r sl l)).1 = colAt r (u + 1) l := by
    rw [gRule_eq]; exact congrArg Prod.fst Rl.rule
  rw [e]; exact Rl.out

open PhaseCertArrLook in
/-- **Heights of a selector since `t₀`**: a robot of `waitingCol` with last executed selection at
level `g` has been at a height in `[g, g + 3]` since `t₀`. -/
theorem lp_h {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (l : Fin k)
    (hlx : l ≠ x) (hly : l ≠ y) (hw : colAt r t l ∈ waitingCol) (u sl : ℕ) (σl : ℝ)
    (hu : SelRecE r t₀ t l u) (Rl : ERec r x y t₀ l sl u σl) :
    ∀ w, t₀ ≤ w → w ≤ t →
      r.posAt sl l 1 ≤ r.posAt w l 1 ∧ r.posAt w l 1 ≤ r.posAt sl l 1 + 3 := by
  have hut := hu.2.1
  have hsu := Rl.hlt
  have Hold := eq_hold W sl Rl.h0 (by omega) l Rl.om σl Rl.hσ (lp_out Rl)
  intro w h1 h2
  rcases le_or_gt w u with h | h
  · rcases le_or_gt w sl with h' | h'
    · rw [Hold w h1 h']; constructor <;> linarith
    · rw [Rl.still w h'.le h]; constructor <;> linarith
  · have hu' : SelRecE r t₀ w l u := ⟨hu.1, h, hu.2.2.1, fun v a b => hu.2.2.2 v a (by omega)⟩
    have := (win_selHist (W.win w h1 h2)).1 l u (lp_back W l hlx hly hw w h1 h2) hu'
    rw [Rl.still u hsu.le le_rfl] at this
    exact ⟨this.1, this.2.1⟩

open PhaseCertArrLook in
/-- **A selector at height below `g + 3` is still on its first leg**: after its executed selection
at `u` it shows the aligning colour of `u + 1`, and it lies on the segment to its landing point. -/
theorem lp_leg {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (l : Fin k)
    (hw : colAt r t l ∈ waitingCol) (ht : t₀ ≤ t) (u sl : ℕ) (σl : ℝ)
    (hu : SelRecE r t₀ t l u) (Rl : ERec r x y t₀ l sl u σl)
    (hlt : r.posAt t l 1 < r.posAt sl l 1 + 3) :
    ∀ w, u < w → w ≤ t → colAt r w l = colAt r (u + 1) l ∧
      r.posAt w l ∈ segment ℝ (r.posAt sl l) (eTgt r σl sl l) := by
  have hut := hu.2.1
  have hsu := Rl.hlt
  have hc : colAt r t l = cAlign1 ∨ colAt r t l = cAlign1o := by
    by_contra hn
    push Not at hn
    have := ((win_selHist (W.win t ht le_rfl)).1 l u hw hu).2.2.2 (Or.inr hn)
    rw [Rl.still u hsu.le le_rfl] at this
    linarith
  have P := eq_persist inst r d W.adm l u hu hc
  have Path := eq_path inst r d W.adm l u t (colAt r t l) hc (eTgt r σl sl l) Rl.mv P
  intro w h1 h2
  refine ⟨by rw [P w h1 h2, P (u + 1) (by omega) (by omega)], ?_⟩
  have := (Path w (by omega) h2).1
  rwa [Rl.pos1] at this

open PhaseCertArrLook in
/-- **Pivots static until a later selection of a line-mate**: if the selector `l` is at height
below `g + 3` at `t`, both pivots showed `pivot`/`free` since its selecting *Look*. -/
theorem lp_pf {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (l : Fin k)
    (hw : colAt r t l ∈ waitingCol) (ht : t₀ ≤ t) (u sl : ℕ) (σl : ℝ)
    (hu : SelRecE r t₀ t l u) (Rl : ERec r x y t₀ l sl u σl)
    (hlt : r.posAt t l 1 < r.posAt sl l 1 + 3) : ∀ w, sl < w → w ≤ t → AlPF r x y w := by
  have L := lp_leg W l hw ht u sl σl hu Rl hlt
  have hs0 := Rl.h0
  intro w h1 h2
  rcases le_or_gt w u with h | h
  · exact Rl.pf w h1 h
  · refine W.h8 w (by omega) (by omega) ⟨l, ?_⟩
    rw [(L w h h2).1]
    rcases Rl.out with h | h <;> rw [h] <;> decide

open PhaseCertArrLook in
/-- **Position of a selector at an earlier moment of its line**: at a time `m > sl` at which it is
not above its level it is still at its selection point. -/
theorem lp_at {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (l : Fin k)
    (hlx : l ≠ x) (hly : l ≠ y) (hw : colAt r t l ∈ waitingCol) (u sl : ℕ) (σl : ℝ)
    (hu : SelRecE r t₀ t l u) (Rl : ERec r x y t₀ l sl u σl) (m : ℕ) (h0 : t₀ ≤ m) (hm : m ≤ t)
    (hle : r.posAt m l 1 ≤ r.posAt sl l 1) :
    r.posAt m l = r.posAt sl l ∧ ∀ w, sl < w → w ≤ m → AlPF r x y w := by
  have hs0 := Rl.h0
  have hsu := Rl.hlt
  have hut := hu.2.1
  rcases le_or_gt m sl with h | h
  · refine ⟨eq_hold W sl Rl.h0 (by omega) l Rl.om σl Rl.hσ (lp_out Rl) m h0 h, ?_⟩
    intro w a b; omega
  rcases le_or_gt m u with h' | h'
  · exact ⟨Rl.still m h.le h', fun w a b => Rl.pf w a (b.trans h')⟩
  · have hu' : SelRecE r t₀ m l u := ⟨hu.1, h', hu.2.2.1, fun v a b => hu.2.2.2 v a (by omega)⟩
    have hwm := lp_back W l hlx hly hw m h0 hm
    have Wm := lp_mono W m hm
    refine ⟨?_, lp_pf Wm l hwm h0 u sl σl hu' Rl (by linarith)⟩
    have hs := (lp_leg Wm l hwm h0 u sl σl hu' Rl (by linarith) m h' le_rfl).2
    obtain ⟨a1, -, a3⟩ := hs_seg (eq_tgt_xy r Rl.hσ sl l).1 hs
    exact a3 (le_antisymm hle a1)

open PhaseCertArrDodge PhaseCertArrLook in
/-- **The horizontal *Compute* of an `align1` robot** (any held snapshot): it stays, or its target
is the half-window point of a pivot on its own side. -/
theorem lp_half {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (s : ℕ)
    (h0 : t₀ ≤ s) (hs : s ≤ t) (l : Fin k) (a : PlaneAdv k) (cf : Fin k → P × Col)
    (hph : (r.state s).phase l = .looked a cf) (hc : colAt r s l = cAlign1) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) :
    (gRule σ (r.posAt s l) cAlign1 (gviewF cf l)).2 = r.posAt s l ∨
      ∃ p, (p = x ∨ p = y) ∧
        AlSideAt (r.posAt s l 0) (cxAt r x y s) cAlign1 (r.posAt s p 0) ∧
        (gRule σ (r.posAt s l) cAlign1 (gviewF cf l)).2 =
          !₂[(r.posAt s p 0 + cxAt r x y s) / 2, r.posAt s l 1] := by
  have DW : DgW inst r d x y t₀ t := ⟨W.adm, W.arr, W.win, W.ent, W.h8⟩
  obtain ⟨m, h1, h2, hcf, -, -, hpx, hpy⟩ := dg_dsnap DW s h0 hs l a cf hph
    (by rw [hc]; decide)
  subst hcf
  have hO : ∀ z ∈ gviewF (r.state m).seen l, z.2 ∈ pivFam →
      z = (r.state m).seen x ∨ z = (r.state m).seen y := by
    intro z hz hzp
    obtain ⟨m', -, rfl⟩ := (Bridge.fb_mem_gviewF _ _ _).1 hz
    by_cases hm : m' ∈ ({x, y} : Finset (Fin k))
    · rcases Finset.mem_insert.1 hm with h | h
      · left; rw [h]
      · right; rw [Finset.mem_singleton.1 h]
    · exact absurd (Finset.mem_union_right _ hzp) (W.ent m (by omega) m' hm)
  have h14 : 14 ≤ |r.posAt m x 0 - r.posAt m y 0| := (W.arr m h1 (by omega)).2.2.1.2.2.2.2.2.1
  have huv0 : r.posAt m x 0 ≠ r.posAt m y 0 := by
    intro h; rw [h, sub_self, abs_zero] at h14; norm_num at h14
  have hcx : cxAt r x y s = (r.posAt m x 0 + r.posAt m y 0) / 2 := by unfold cxAt; rw [hpx, hpy]
  rw [hcx]
  rcases PhaseCertLookS1Align1.a1_tgt_side hσ (r.posAt s l) (Or.inl rfl) _ _ _ hO
      (by simp only [PhaseCertArrExp.seen_eq]; exact huv0) with h | ⟨w, hw, h, hs⟩
  · exact Or.inl h
  · right
    rcases hw with rfl | rfl
    · simp only [PhaseCertArrExp.seen_eq] at h hs
      exact ⟨x, Or.inl rfl, by rw [hpx]; exact hs, by rw [hpx]; exact h⟩
    · simp only [PhaseCertArrExp.seen_eq] at h hs
      exact ⟨y, Or.inr rfl, by rw [hpy]; exact hs, by rw [hpy]; exact h⟩

open PhaseCertArrDodge PhaseCertArrLook PrefreeGeo in
/-- **The landing side of a selector** (C1): a robot that selected `align1` at least `R` out on
side `e` stays at least `R / 2` out on side `e` through its horizontal move and its landing, with
its pending targets, as long as centre and radius are `c`, `R`. -/
theorem lp_land {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (l : Fin k)
    (hlx : l ≠ x) (hly : l ≠ y) (hw : colAt r t l ∈ waitingCol) (u sl : ℕ) (σl : ℝ)
    (hu : SelRecE r t₀ t l u) (Rl : ERec r x y t₀ l sl u σl)
    (o1 : colAt r (u + 1) l = cAlign1) (c R e : ℝ) (he : e = 1 ∨ e = -1) (hR : 7 ≤ R)
    (hC : ∀ w, u < w → w ≤ t → cxAt r x y w = c ∧ radAt r x y w = R)
    (h0 : R ≤ e * (r.posAt sl l 0 - c)) :
    ∀ w, u + 1 ≤ w → w ≤ t → colAt r w l ≠ cAlign1o ∧ R / 2 ≤ e * (r.posAt w l 0 - c) ∧
      ∀ z : P, (r.state w).phase l = .moving z → R / 2 ≤ e * (z 0 - c) := by
  have hTl := (eq_tgt_xy r Rl.hσ sl l).2
  have hT : R / 2 ≤ e * (eTgt r σl sl l 0 - c) := by
    have := abs_le.1 hTl; rcases he with rfl | rfl <;> linarith [this.1, this.2]
  have hu0 := hu.1
  intro w hw1
  induction w, hw1 using Nat.le_induction with
  | base =>
    intro _
    refine ⟨by rw [o1]; decide, by rw [Rl.pos1]; linarith, fun z hz => ?_⟩
    rw [Rl.mv] at hz; injection hz with hz; rw [← hz]; exact hT
  | succ w hw1 ih =>
    intro hwt
    obtain ⟨hno, hp, hm⟩ := ih (by omega)
    rcases al_rstep inst r d W.adm w l with ⟨hp1, hc1, hph1⟩ | ⟨-, hid, hp1, hc1, hph1⟩ |
      ⟨hev, a, cf, hph, hp1, hcp, hcc, σ, hσ, hcn, hpn⟩ | ⟨z, q, -, hph, hon, hc1, hph1⟩ |
      ⟨z, -, hph, hp1, hc1, hph1⟩
    · rw [hp1, hc1, hph1]; exact ⟨hno, hp, hm⟩
    · rw [hp1, hc1, hph1]; exact ⟨hno, hp, fun z hz => by cases hz⟩
    · rw [hcp, hcc] at hcn hpn
      have hb := lp_back W l hlx hly hw (w + 1) (by omega) hwt
      have hb0 := lp_back W l hlx hly hw w (by omega) (by omega)
      have stay : (gRule σ (r.posAt w l) (colAt r w l) (gviewF cf l)).2 = r.posAt w l →
          R / 2 ≤ e * (r.posAt (w + 1) l 0 - c) ∧ ∀ z : P,
            (r.state (w + 1)).phase l = .moving z → R / 2 ≤ e * (z 0 - c) := by
        intro h
        refine ⟨by rw [hp1]; exact hp, fun z hz => ?_⟩
        rw [hpn, h] at hz; injection hz with hz; rw [← hz]; exact hp
      have hnex : ¬ SelExec r l w := hu.2.2.2 w (by omega) (by omega)
      rcases lp_wait _ hb with h | h | h | h | h
      · exact ⟨by rw [h]; decide, stay (offmid_grule_tgt hσ _ _ _ (Or.inl (by rw [← hcn]; exact h)))⟩
      · exact ⟨by rw [h]; decide, stay (offmid_grule_tgt hσ _ _ _ (Or.inr (by rw [← hcn]; exact h)))⟩
      · refine ⟨by rw [h]; decide, stay ?_⟩
        rcases lp_wait _ hb0 with h' | h' | h' | h' | h'
        · exact absurd ⟨hev, Or.inl h', Or.inl h⟩ hnex
        · exact absurd ⟨hev, Or.inr h', Or.inl h⟩ hnex
        · rw [h'] at hcn ⊢; exact eq_stay hσ _ _ (Or.inl rfl) _ (hcn.symm.trans h)
        · exact absurd h' hno
        · exfalso; rw [h', h] at hcn
          have e1 := congrArg Prod.fst (PhaseCertArrStepWinOff.sh_al2 (flipX σ (r.posAt w l))
            (flipO σ (gviewF cf l)))
          have : cAlign1 = cOff := hcn.trans e1
          exact absurd this (by decide)
      · exfalso
        rcases lp_wait _ hb0 with h' | h' | h' | h' | h'
        · exact absurd ⟨hev, Or.inl h', Or.inr h⟩ hnex
        · exact absurd ⟨hev, Or.inr h', Or.inr h⟩ hnex
        · rw [h', h] at hcn
          have hcn' : cAlign1o = (bRule (flipX σ (r.posAt w l)) cAlign1
            (flipO σ (gviewF cf l))).1 := hcn
          rcases al_al1 (flipX σ (r.posAt w l)) cAlign1 (Or.inl rfl) (flipO σ (gviewF cf l))
            with ⟨-, hr⟩ | hr <;> rw [hr] at hcn' <;>
              (dsimp only at hcn'; exact absurd hcn' (by decide))
        · exact absurd h' hno
        · rw [h', h] at hcn
          have e1 := congrArg Prod.fst (PhaseCertArrStepWinOff.sh_al2 (flipX σ (r.posAt w l))
            (flipO σ (gviewF cf l)))
          have : cAlign1o = cOff := hcn.trans e1
          exact absurd this (by decide)
      · refine ⟨by rw [h]; decide, ?_⟩
        rcases lp_wait _ hb0 with h' | h' | h' | h' | h'
        · exact absurd (hcn.symm.trans h) (PhaseCertArrStepWinOff.sh_off_not_al2 _ _ _ (Or.inl h'))
        · exact absurd (hcn.symm.trans h) (PhaseCertArrStepWinOff.sh_off_not_al2 _ _ _ (Or.inr h'))
        · rw [h'] at hpn stay
          rcases lp_half W w (by omega) (by omega) l a cf hph h' σ hσ with h2 | ⟨p, hpp, hsd, h2⟩
          · exact stay h2
          · refine ⟨by rw [hp1]; exact hp, fun z hz => ?_⟩
            obtain ⟨hcw, hRw⟩ := hC w (by omega) (by omega)
            have hpR := eq_piv_R r x y w p hpp
            rw [hcw] at hsd h2 hpR
            rw [hRw] at hpR
            have := eq_side_R he (by linarith) (by linarith) hpR hsd
            rw [hpn, h2] at hz; injection hz with hz; rw [← hz, dg_v0]; linarith
        · exact absurd h' hno
        · exfalso; rw [h', h] at hcn
          have e1 := congrArg Prod.fst (PhaseCertArrStepWinOff.sh_al2 (flipX σ (r.posAt w l))
            (flipO σ (gviewF cf l)))
          have : cAlign2 = cOff := hcn.trans e1
          exact absurd this (by decide)
    · have hz := hm z hph
      refine ⟨by rw [hc1]; exact hno, fl_seg hp hz hon, fun z' hz' => ?_⟩
      rw [hph1] at hz'; injection hz' with hz'; rw [← hz']; exact hz
    · refine ⟨by rw [hc1]; exact hno, by rw [hp1]; exact hm z hph, fun z' hz' => ?_⟩
      rw [hph1] at hz'; cases hz'

open PhaseCertArrLook in
/-- **An aligner and another selector are on opposite sides** (all executed selections of robots
still in play are at one level): `i` has the record `Ri` and has been on its first leg up to `t`
(possibly its *Compute* is at `t`); `l` waits at `m ∈ [si, t]` with last executed
selection at `u < m`.  Both levels
are equal (`al_low` at both selecting *Look*s), both outputs are `align1`, the two selection points
are at least `R` out on opposite sides, and centre and radius have not changed since either
*Look*. -/
theorem lp_opp_at {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t)
    (i l : Fin k) (hil : i ≠ l) (si v : ℕ) (σi : ℝ) (Ri : ERec r x y t₀ i si v σi) (hvt : v ≤ t)
    (Li : ∀ w, v < w → w ≤ t → (colAt r w i = cAlign1 ∨ colAt r w i = cAlign1o) ∧
      r.posAt w i ∈ segment ℝ (r.posAt si i) (eTgt r σi si i))
    (hlx : l ≠ x) (hly : l ≠ y) (m : ℕ) (hmt : m ≤ t) (hsm : si ≤ m)
    (hw : colAt r m l ∈ waitingCol) (u sl : ℕ) (σl : ℝ) (hu : SelRecE r t₀ m l u) (Rl : ERec r x y t₀ l sl u σl) :
    r.posAt sl l 1 = r.posAt si i 1 ∧ colAt r (v + 1) i = cAlign1 ∧ colAt r (u + 1) l = cAlign1 ∧
      (∀ w, sl ≤ w → w ≤ t → cxAt r x y w = cxAt r x y t ∧ radAt r x y w = radAt r x y t) ∧
      (∀ w, si ≤ w → w ≤ t → cxAt r x y w = cxAt r x y t ∧ radAt r x y w = radAt r x y t) ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ radAt r x y t ≤ s * (r.posAt si i 0 - cxAt r x y t) ∧
        radAt r x y t ≤ -s * (r.posAt sl l 0 - cxAt r x y t) := by
  have hsi0 := Ri.h0
  have hsl0 := Rl.h0
  have hsiv := Ri.hlt
  have hslu := Rl.hlt
  have hut := hu.2.1
  have hgi := Ri.high
  have hgl := Rl.high
  have Hl := lp_h (lp_mono W m hmt) l hlx hly hw u sl σl hu Rl
  have Holdi := eq_hold W si Ri.h0 (by omega) i Ri.om σi Ri.hσ (lp_out Ri)
  have hTi := (eq_tgt_xy r Ri.hσ si i).1
  have Hi : ∀ w, t₀ ≤ w → w ≤ t →
      r.posAt si i 1 ≤ r.posAt w i 1 ∧ r.posAt w i 1 ≤ r.posAt si i 1 + 3 := by
    intro w h1 h2
    rcases le_or_gt w v with h | h
    · rcases le_or_gt w si with h' | h'
      · rw [Holdi w h1 h']; constructor <;> linarith
      · rw [Ri.still w h'.le h]; constructor <;> linarith
    · obtain ⟨a1, a2, -⟩ := hs_seg hTi (Li w h h2).2
      exact ⟨a1, a2⟩
  have hl_si : r.posAt si l 1 ≤ r.posAt si i 1 := by
    rcases al_low W si hsi0 (by omega) i Ri.hσ Ri.two Ri.sec l with h | h
    · exact h
    · linarith [(Hl si hsi0 (by omega)).2]
  have hi_sl : r.posAt sl i 1 ≤ r.posAt sl l 1 := by
    rcases al_low W sl hsl0 (by omega) l Rl.hσ Rl.two Rl.sec i with h | h
    · exact h
    · linarith [(Hi sl hsl0 (by omega)).2]
  have hg : r.posAt sl l 1 = r.posAt si i 1 :=
    le_antisymm ((Hl si hsi0 (by omega)).1.trans hl_si) ((Hi sl hsl0 (by omega)).1.trans hi_sl)
  have hsne : sl ≠ si := by
    intro h
    have h1 := Rl.look
    rw [h, Ri.look] at h1
    injection h1 with h1
    exact hil h1
  have PFi : ∀ w, si < w → w ≤ t → AlPF r x y w := by
    intro w h1 h2
    rcases le_or_gt w v with h | h
    · exact Ri.pf w h1 h
    · refine W.h8 w (by omega) (by omega) ⟨i, ?_⟩
      rcases (Li w h h2).1 with h | h <;> rw [h] <;> decide
  have Ci := eq_cxc inst r d W.adm x y si t PFi
  rcases lt_or_gt_of_ne hsne with hs | hs
  · obtain ⟨hp12, hpf⟩ := lp_at (lp_mono W m hmt) l hlx hly hw u sl σl hu Rl si hsi0 (by omega)
      (by rw [hg]; exact hl_si)
    have PFl : ∀ w, sl < w → w ≤ t → AlPF r x y w := fun w h1 h2 => by
      rcases le_or_gt w si with h | h
      · exact hpf w h1 h
      · exact PFi w h h2
    have Cl := eq_cxc inst r d W.adm x y sl t PFl
    obtain ⟨o1, o2, e, he, h1, h2⟩ := eq_pair W l i hil.symm sl u si v σl σi Rl Ri (by omega)
      hs (fun _ => lp_back (lp_mono W m hmt) l hlx hly hw si hsi0 hsm) hg hp12 _ _ (Cl sl le_rfl (by omega)).1 (Cl si hs.le (by omega)).1
      (Cl si hs.le (by omega)).2
    refine ⟨hg, o2, o1, Cl, Ci, -e, by rcases he with rfl | rfl <;> norm_num, h2, by linarith⟩
  · have hp12 : r.posAt sl i = r.posAt si i := by
      have hle : r.posAt sl i 1 ≤ r.posAt si i 1 := by rw [← hg]; exact hi_sl
      rcases le_or_gt sl v with h | h
      · exact Ri.still sl hs.le h
      · obtain ⟨a1, -, a3⟩ := hs_seg hTi (Li sl h (by omega)).2
        exact a3 (le_antisymm hle a1)
    obtain ⟨o1, o2, e, he, h1, h2⟩ := eq_pair W i l hil si v sl u σi σl Ri Rl (by omega)
      hs (fun h => by rcases (Li sl h (by omega)).1 with h | h <;> rw [h] <;> decide) hg.symm hp12 _ _ (Ci si le_rfl (by omega)).1 (Ci sl hs.le (by omega)).1
      (Ci sl hs.le (by omega)).2
    exact ⟨hg, o1, o2, fun w h1 h2 => Ci w (by omega) h2, Ci, e, he, h1, h2⟩

open PhaseCertArrLook in
/-- `lp_opp_at` at `m = t`. -/
theorem lp_opp {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t)
    (i l : Fin k) (hil : i ≠ l) (si v : ℕ) (σi : ℝ) (Ri : ERec r x y t₀ i si v σi) (hvt : v ≤ t)
    (Li : ∀ w, v < w → w ≤ t → (colAt r w i = cAlign1 ∨ colAt r w i = cAlign1o) ∧
      r.posAt w i ∈ segment ℝ (r.posAt si i) (eTgt r σi si i))
    (hlx : l ≠ x) (hly : l ≠ y) (hw : colAt r t l ∈ waitingCol) (u sl : ℕ) (σl : ℝ)
    (hu : SelRecE r t₀ t l u) (Rl : ERec r x y t₀ l sl u σl) :
    r.posAt sl l 1 = r.posAt si i 1 ∧ colAt r (v + 1) i = cAlign1 ∧ colAt r (u + 1) l = cAlign1 ∧
      (∀ w, sl ≤ w → w ≤ t → cxAt r x y w = cxAt r x y t ∧ radAt r x y w = radAt r x y t) ∧
      (∀ w, si ≤ w → w ≤ t → cxAt r x y w = cxAt r x y t ∧ radAt r x y w = radAt r x y t) ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ radAt r x y t ≤ s * (r.posAt si i 0 - cxAt r x y t) ∧
        radAt r x y t ≤ -s * (r.posAt sl l 0 - cxAt r x y t) :=
  lp_opp_at W i l hil si v σi Ri hvt Li hlx hly t le_rfl (by have := Ri.hlt; omega) hw u sl σl hu Rl

open PhaseCertArrLook PrefreeGeo in
/-- **A relanded robot only dodges, outward** (C1): a fresh selector `l` that already executed a
selection does not align (`eq_hold`), stands `3` above its level, and its dodge leg leans away
from the centre. -/
theorem lp_lean {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (ht : t₀ ≤ t)
    (l : Fin k) (hc : colAt r t l = cOff ∨ colAt r t l = cMid) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hout : (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).1 ∈
      ({cAlign1, cMv1, cAlign1o} : Finset Col)) (u sl : ℕ) (σl : ℝ)
    (hu : SelRecE r t₀ t l u) (Rl : ERec r x y t₀ l sl u σl) :
    r.posAt t l 1 = r.posAt sl l 1 + 3 ∧ ∀ e : ℝ, (e = 1 ∨ e = -1) →
      0 < e * (r.posAt t l 0 - cxAt r x y t) →
      e * (r.posAt t l 0 - cxAt r x y t) ≤
        e * ((gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).2 0 - cxAt r x y t) := by
  have hwl : colAt r t l ∈ waitingCol := by rcases hc with h | h <;> rw [h] <;> decide
  have hh : r.posAt t l 1 = r.posAt sl l 1 + 3 := by
    have := ((win_selHist (W.win t ht le_rfl)).1 l u hwl hu).2.2.2 (Or.inr (by
      rcases hc with h | h <;> rw [h] <;> decide))
    rw [Rl.still u Rl.hlt.le le_rfl] at this; exact this
  refine ⟨hh, fun e he hpos => ?_⟩
  have hb : (bRule (flipX σ (r.posAt t l)) (colAt r t l) (flipO σ (viewAt r t l))).1 ∈
      dodgeFam := by
    have h : (bRule (flipX σ (r.posAt t l)) (colAt r t l) (flipO σ (viewAt r t l))).1 ∈
        ({cAlign1, cMv1, cAlign1o} : Finset Col) := hout
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h <;> rw [h] <;> decide
  obtain ⟨hT, -, -, hr⟩ := al_off _ _ _ hc hb
  obtain ⟨-, hcxv, -⟩ := al_view W t ht le_rfl l hσ hT
  have hss := sq_sigma hσ
  rcases hr with ⟨-, hrule⟩ | ⟨-, -, hrule⟩
  · have e0 : (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).2 =
      flipX σ (bRule (flipX σ (r.posAt t l)) (colAt r t l) (flipO σ (viewAt r t l))).2 := rfl
    have hfx : flipX σ (r.posAt t l) 0 = σ * r.posAt t l 0 := flip_apply0 σ _
    have hcx' : cx (flipO σ (viewAt r t l)) = σ * cxAt r x y t := hcxv
    rw [e0, hrule, hfx, hcx', al_sgn hσ he hpos, flip_apply0]
    obtain ⟨u1, -⟩ := UpAngleFeas.upDest'_shift (flipX σ (r.posAt t l))
      (flipO σ (viewAt r t l)) (al_pm hσ he)
    rw [hfx] at u1
    set D := upDest' (flipX σ (r.posAt t l)) (flipO σ (viewAt r t l)) (σ * e) 3 0
    have e1 : e * (σ * D - cxAt r x y t) - e * (r.posAt t l 0 - cxAt r x y t) =
        σ * e * (D - σ * r.posAt t l 0) := by linear_combination (-e * r.posAt t l 0) * -hss
    linarith
  · exfalso
    have ho : (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).1 = cAlign1 ∨
        (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).1 = cAlign1o := by
      rw [gRule_eq]
      rcases hrule with h | h
      · left; exact congrArg Prod.fst h
      · right; exact congrArg Prod.fst h
    have := eq_hold W t ht le_rfl l hc σ hσ ho sl Rl.h0 (by have := Rl.hlt; have := hu.2.1; omega)
    rw [this] at hh; linarith

open PhaseCertArrLook in
/-- **C1, equal line, case `g + 3 = h`, moving aligner** (PROVED): `l` already executed a
selection at `i`'s level (`SelHist` (4)), so `lp_opp` puts the two selection points on opposite
sides; `l` has landed `R / 2` out on its side (`lp_land`) and dodges outward (`lp_lean`), and `i`'s
half-window path stays `R / 2` out on the other side. -/
theorem c1_up_mv (k : ℕ) (inst : PlaneInstance k)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (x y : Fin k) (t₀ t : ℕ) (ht : t₀ ≤ t) (W : AlW inst r d x y t₀ t)
    (l : Fin k) (hev : r.ev t = .look l) (hlx : l ≠ x) (hly : l ≠ y)
    (hc : colAt r t l = cOff ∨ colAt r t l = cMid) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (htg : tgt r (t + 1) l = (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).2)
    (hout : (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).1 ∈
      ({cAlign1, cMv1, cAlign1o} : Finset Col))
    (i : Fin k) (v : ℕ) (hil : i ≠ l) (hci : colAt r t i = cAlign1 ∨ colAt r t i = cAlign1o)
    (hv : SelRecE r t₀ t i v) (hg3 : r.posAt v i 1 + 3 = r.posAt t l 1) :
    ∀ w : P, (r.state (t + 1)).phase i = .moving w → ∀ p, (p = x ∨ p = y) →
      AlSideAt (w 0) (cxAt r x y (t + 1)) (colAt r (t + 1) i) (r.posAt (t + 1) p 0) →
      ∀ z ∈ segment ℝ w !₂[(r.posAt (t + 1) p 0 + cxAt r x y (t + 1)) / 2, w 1],
        ∀ q ∈ res r (t + 1) l, 2 ≤ dist z q ∧
          ((z = w ∧ q = r.posAt (t + 1) l) ∨ 2 < dist z q) := by
  have hlk : ∀ m, r.posAt (t + 1) m = r.posAt t m ∧ colAt r (t + 1) m = colAt r t m :=
    fun m => fl_look r t l hev m
  have hwi : colAt r t i ∈ waitingCol := by rcases hci with h | h <;> rw [h] <;> decide
  have hwl : colAt r t l ∈ waitingCol := by rcases hc with h | h <;> rw [h] <;> decide
  have hvt := hv.2.1
  obtain ⟨si, σi, Ri⟩ := eq_rec W i v hv.1 hvt hv.2.2.1
  have Pi := eq_persist inst r d W.adm i v hv hci
  have PathI := eq_path inst r d W.adm i v t (colAt r t i) hci (eTgt r σi si i) Ri.mv Pi
  have Li : ∀ w, v < w → w ≤ t → (colAt r w i = cAlign1 ∨ colAt r w i = cAlign1o) ∧
      r.posAt w i ∈ segment ℝ (r.posAt si i) (eTgt r σi si i) := fun w h1 h2 =>
    ⟨by rw [Pi w h1 h2]; exact hci, by have := (PathI w h1 h2).1; rwa [Ri.pos1] at this⟩
  obtain ⟨u, hu⟩ : ∃ u, SelRecE r t₀ t l u := by
    rcases lp_rec W l hlx hly hwl with h | ⟨-, hp⟩
    · exact h
    · have h4 := (win_selHist (W.win t ht le_rfl)).2.2.2 l i (Ne.symm hil) hwl
      by_contra hn
      push Not at hn
      have := h4 hn hwi (r.posAt v i 1) (Or.inl ⟨v, hv, rfl⟩)
      linarith
  obtain ⟨sl, σl, Rl⟩ := eq_rec W l u hu.1 hu.2.1 hu.2.2.1
  obtain ⟨-, oi, ol, Cl, -, s, hs, hiR, hlR⟩ := lp_opp W i l hil si v σi Ri hvt.le Li hlx hly hwl
    u sl σl hu Rl
  have hR := al_rad W t ht le_rfl
  have hns : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> norm_num
  have hslu := Rl.hlt
  obtain ⟨-, hlp, -⟩ := lp_land W l hlx hly hwl u sl σl hu Rl ol _ _ (-s) hns hR
    (fun w h1 h2 => Cl w (by omega) h2) hlR t hu.2.1 le_rfl
  have hln := (lp_lean W ht l hc σ hσ hout u sl σl hu Rl).2 (-s) hns (by linarith)
  have hTi := (eq_tgt_xy r Ri.hσ si i).2
  intro w hmw p hp hside z hz q hq
  have hmw' : (r.state t).phase i = .moving w := by
    rw [← (PhaseCertArrExp.unch_of inst r d W.adm t (Or.inl hev) i hil).2.2.1]; exact hmw
  have hw := (PathI t hvt le_rfl).2.1 w hmw'
  subst hw
  have hcit : colAt r t i = cAlign1 := (Pi (v + 1) (by omega) (by omega)).symm.trans oi
  rw [fl_cx r t l hev x y, (hlk i).2, (hlk p).1, hcit] at hside
  rw [fl_cx r t l hev x y, (hlk p).1] at hz
  have hiT : radAt r x y t - 5 / 4 ≤ s * (eTgt r σi si i 0 - cxAt r x y t) := by
    have := abs_le.1 hTi; rcases hs with rfl | rfl <;> linarith [this.1, this.2]
  have hpR := eq_side_R hs (by linarith) (by linarith) (eq_piv_R r x y t p hp) hside
  have hz' : radAt r x y t / 2 ≤ s * (z 0 - cxAt r x y t) := by
    refine fl_seg (by linarith) ?_ hz
    rw [PhaseCertArrDodge.dg_v0]; linarith
  have hq' : radAt r x y t / 2 ≤ -s * (q 0 - cxAt r x y t) := by
    unfold res at hq
    rw [(hlk l).1, htg] at hq
    exact fl_seg hlp (by linarith) hq
  have := eq_sep2 hs (by linarith) hz' hq'
  exact ⟨this.le, Or.inr this⟩

open PhaseCertArrLook in
/-- **A selector and a `move1` robot of its level are on opposite sides**: `j` has the record `Rj`
(its `DodgeSel` *Look* `m`), `l` has its last executed selection at `u < t`.  Unless `j` selected
more than `2` above `l`'s level, both selected on one line; `l` output `align1` at least `R` out on
a side `s`, `j` was strictly on side `-s`, and centre and radius have not changed since `l`'s
selecting *Look*. -/
theorem lp_mv {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t)
    (j l : Fin k) (hjl : j ≠ l) (hjx : j ≠ x) (hjy : j ≠ y) (m : ℕ) (σj : ℝ) (Z : P)
    (Rj : MRec r x y t₀ j m t σj Z)
    (hlx : l ≠ x) (hly : l ≠ y) (hw : colAt r t l ∈ waitingCol) (u sl : ℕ) (σl : ℝ)
    (hu : SelRecE r t₀ t l u) (Rl : ERec r x y t₀ l sl u σl) :
    r.posAt sl l 1 ≤ r.posAt m j 1 ∧ (r.posAt sl l 1 + 2 < r.posAt m j 1 ∨
      (r.posAt m j 1 = r.posAt sl l 1 ∧ colAt r (u + 1) l = cAlign1 ∧
      (∀ w, sl ≤ w → w ≤ t → cxAt r x y w = cxAt r x y t ∧ radAt r x y w = radAt r x y t) ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ radAt r x y t ≤ s * (r.posAt sl l 0 - cxAt r x y t) ∧
        s * (r.posAt m j 0 - cxAt r x y t) < 0)) := by
  have hsl0 := Rl.h0
  have hslu := Rl.hlt
  have hut := hu.2.1
  have hmt := Rj.hlt
  have hm0 := Rj.h0
  have hgl := Rl.high
  have Hl := lp_h W l hlx hly hw u sl σl hu Rl
  have hlH : ∀ w, t₀ ≤ w → w ≤ t →
      r.posAt sl l 1 ≤ r.posAt w l 1 ∧ r.posAt w l 1 + 2 < lpY r x t₀ := fun w h1 h2 =>
    ⟨(Hl w h1 h2).1, by linarith [(Hl w h1 h2).2]⟩
  have hD1 := (W.arr m hm0 hmt.le).2.2.2.2.1.1 j Rj.om
  have hgj : r.posAt m j 1 + 5 < lpY r x t₀ := by rcases hD1 with h | ⟨h, -⟩ <;> linarith
  have hlm : r.posAt m l 1 ≤ r.posAt m j 1 := by
    rcases al_low W m hm0 hmt.le j Rj.hσ Rj.two Rj.sec l with h | h
    · exact h
    · linarith [(hlH m hm0 hmt.le).2]
  have hge : r.posAt sl l 1 ≤ r.posAt m j 1 := (Hl m hm0 hmt.le).1.trans hlm
  refine ⟨hge, ?_⟩
  by_cases hhi : r.posAt sl l 1 + 2 < r.posAt m j 1
  · exact Or.inl hhi
  right
  push Not at hhi
  have hsne : m ≠ sl := by
    intro h; have h1 := Rj.look; rw [h, Rl.look] at h1; injection h1 with h1; exact hjl h1.symm
  obtain ⟨hpos, hlev⟩ : r.posAt sl j = r.posAt m j ∧ r.posAt m j 1 = r.posAt sl l 1 := by
    rcases lt_or_gt_of_ne hsne with hlt' | hgt'
    · obtain ⟨a1, a2, a3⟩ := hs_seg Rj.zy (Rj.seg sl hlt'.le (by omega))
      rcases al_low W sl Rl.h0 (by omega) l Rl.hσ Rl.two Rl.sec j with h | h
      · have e : r.posAt sl j 1 = r.posAt m j 1 := by linarith
        exact ⟨a3 e, by linarith⟩
      · exfalso; linarith
    · by_cases hoff : ∀ w, t₀ ≤ w → w ≤ m → colAt r w j = cOff ∨ colAt r w j = cMid
      · have hOS : ∀ w, t₀ ≤ w → w ≤ m → r.posAt w j = r.posAt t₀ j := fun w h1 h2 =>
          (W.win w h1 (by omega)).2.2.2.2.2.2.2.2.1 j
            (fun v hv1 hv2 => hoff v hv1 (hv2.trans h2))
        have e : r.posAt sl j = r.posAt m j := by
          rw [hOS sl Rl.h0 (by omega), hOS m Rj.h0 le_rfl]
        refine ⟨e, ?_⟩
        rcases al_low W sl Rl.h0 (by omega) l Rl.hσ Rl.two Rl.sec j with h | h
        · rw [e] at h; linarith
        · rw [e] at h; linarith
      · exfalso
        push Not at hoff
        obtain ⟨w, hw0, hwm, hw1, hw2⟩ := hoff
        have := hs_left W j l hjx hjy m Rj.h0 hmt.le Rj.om (r.posAt sl l 1) hlH w hw0 hwm
          (fun h => h.elim hw1 hw2)
        linarith
  obtain ⟨e, z, Sl⟩ := er_sel W Rl (by omega)
  exact (ln_dodge W l j hjl sl t m hsl0 Sl Rj le_rfl (by omega) hsne hpos hlev
    (lp_at W l hlx hly hw u sl σl hu Rl m hm0 hmt.le (by rw [← hlev]; exact hlm)).2).elim

/-- The way of a `move1` robot from an outward landing point `Z` to `h2` stays on its side. -/
theorem lp_mvside {xj Z0 c s e Y : ℝ} {A z : P} (hs : s = 1 ∨ s = -1) (he : e = 1 ∨ e = -1)
    (hj : s * (xj - c) < 0) (hout : 0 ≤ (xj - c) * (Z0 - xj)) (hA : A 0 = Z0)
    (hje : 0 < e * (Z0 - c)) (hz : z ∈ segment ℝ A !₂[c + 3 * e, Y]) :
    e = -s ∧ 0 < e * (z 0 - c) := by
  have h3 : 0 < e * ((!₂[c + 3 * e, Y] : P) 0 - c) := by
    rw [PhaseCertArrDodge.dg_v0]; rcases he with rfl | rfl <;> norm_num
  refine ⟨?_, lt_of_lt_of_le (lt_min (by rw [hA]; exact hje) h3)
    (fl_seg (min_le_left _ _) (min_le_right _ _) hz)⟩
  rcases he with rfl | rfl <;> rcases hs with rfl | rfl
  · exfalso
    nlinarith [mul_neg_of_neg_of_pos (show xj - c < 0 by linarith)
      (show 0 < Z0 - c by linarith), sq_nonneg (xj - c)]
  · norm_num
  · rfl
  · exfalso
    nlinarith [mul_neg_of_neg_of_pos (show c - xj < 0 by linarith)
      (show 0 < c - Z0 by linarith), sq_nonneg (xj - c)]

open PhaseCertArrLook in
/-- **C1, dodger part** (PROVED): a fresh selector `l` against an idle `move1` robot `j`.
`al_low` at both *Look*s: `j` stands on `l`'s line and `l` has risen since `j`'s selection, so `l`
executed a selection on `j`'s old line; `lp_mv` puts them on opposite sides, `l` is `R / 2` out
(`lp_land`, `lp_lean`) and `j`'s way to `h2` stays on the other side. -/
theorem c1_fld (k : ℕ) (inst : PlaneInstance k)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (x y : Fin k) (t₀ t : ℕ) (ht : t₀ ≤ t) (W : AlW inst r d x y t₀ t)
    (l : Fin k) (hev : r.ev t = .look l) (hlx : l ≠ x) (hly : l ≠ y)
    (hc : colAt r t l = cOff ∨ colAt r t l = cMid) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (htg : tgt r (t + 1) l = (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).2)
    (hout : (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).1 ∈
      ({cAlign1, cMv1, cAlign1o} : Finset Col)) :
    FLD r x y t₀ t l := by
  have hlk : ∀ m, r.posAt (t + 1) m = r.posAt t m ∧ colAt r (t + 1) m = colAt r t m :=
    fun m => fl_look r t l hev m
  have hwl : colAt r t l ∈ waitingCol := by rcases hc with h | h <;> rw [h] <;> decide
  intro j hjl hcj hidj e he hje z hz q hq
  rw [(hlk j).2] at hcj
  have hidj' : (r.state t).phase j = .idle := by
    rw [← (PhaseCertArrExp.unch_of inst r d W.adm t (Or.inl hev) j hjl).2.2.1]; exact hidj
  rw [(hlk j).1, fl_cx r t l hev x y] at hje hz
  have hPt := (W.arr t ht le_rfl).2.2.1
  have hjx : j ≠ x := by
    intro h; have := hPt.1; rw [← h, hcj] at this; exact absurd this (by decide)
  have hjy : j ≠ y := by
    intro h; have := hPt.2.1; rw [← h, hcj] at this; exact absurd this (by decide)
  obtain ⟨m, σj, Z, Rj⟩ := mv_rec W t ht le_rfl j hcj
  have hjZ : r.posAt t j = Z := Rj.idz fun z hz => by rw [hidj'] at hz; cases hz
  obtain ⟨hT, -, hsec, -⟩ := c1_view _ _ _ hc σ hout
  have hD := (W.arr t ht le_rfl).2.2.2.2.1
  have hj2 : r.posAt t j 1 + 2 < lpY r x t₀ := by
    rcases (hD.2.2.2.1 j hcj).1.2 with h | h <;> linarith [h.1]
  have hjl1 : r.posAt m j 1 + 3 ≤ r.posAt t l 1 := by
    rw [← Rj.zy, ← hjZ]
    rcases al_low W t ht le_rfl l hσ hT hsec j with h | h
    · exact h
    · linarith
  rcases lp_rec W l hlx hly hwl with ⟨u, hu⟩ | ⟨-, hp⟩
  swap
  · exfalso
    have hl5 : r.posAt t l 1 + 5 < lpY r x t₀ := by
      rcases hD.1 l hc with h | ⟨h, -⟩ <;> linarith
    have := hp m Rj.h0 Rj.hlt.le
    rcases al_low W m Rj.h0 Rj.hlt.le j Rj.hσ Rj.two Rj.sec l with h | h <;> rw [this] at h <;>
      linarith
  obtain ⟨sl, σl, Rl⟩ := eq_rec W l u hu.1 hu.2.1 hu.2.2.1
  obtain ⟨hh, hln⟩ := lp_lean W ht l hc σ hσ hout u sl σl hu Rl
  rcases (lp_mv W j l hjl hjx hjy m σj Z Rj hlx hly hwl u sl σl hu Rl).2 with h |
    ⟨-, ol, Cl, s, hs, hlR, hjn⟩
  · linarith
  have hR := al_rad W t ht le_rfl
  have hslu := Rl.hlt
  obtain ⟨-, hlp, -⟩ := lp_land W l hlx hly hwl u sl σl hu Rl ol _ _ s hs hR
    (fun w h1 h2 => Cl w (by omega) h2) hlR t hu.2.1 le_rfl
  have hln' := hln s hs (by linarith)
  have hzo := Rj.zout
  have hcm : cxAt r x y m = cxAt r x y t := by unfold cxAt; rw [Rj.px, Rj.py]
  rw [hcm] at hzo
  obtain ⟨hes, hz0⟩ := lp_mvside hs he hjn hzo (by rw [hjZ]) (by rw [← hjZ]; exact hje) hz
  have hq' : radAt r x y t / 2 ≤ s * (q 0 - cxAt r x y t) := by
    unfold res at hq
    rw [(hlk l).1, htg] at hq
    exact fl_seg hlp (by linarith) hq
  have hd := pc_abs_x z q
  have h2 : 2 < |z 0 - q 0| := by
    subst hes
    rcases hs with rfl | rfl
    · rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact ⟨by linarith, Or.inr (by linarith)⟩

/-- **C1** (PROVED): a fresh selecting *Look* of an `off`/`mid` robot (`align1`, `move1`,
`align1o`): aligners by levels (`flc_off_fla_of`), on one line by `c1_eq`, `c1_up_idle`,
`c1_up_mv`; idle `move1` robots by `c1_fld`. -/
theorem flc_off (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k)
    (x y : Fin k) (t₀ t : ℕ) (hxy : ({x, y} : Finset (Fin k)) = {a, b}) (ht : t₀ ≤ t)
    (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hinv : ∀ s ≤ t + 1, Inv r s)
    (hent : Entrants r {a, b} (t + 1)) (hno : NoEntryRule r {a, b} t)
    (hX : ExpNoDodge r x y (t + 1)) (hA : ArrInv r x y t₀ (t + 1))
    (l : Fin k) (hev : r.ev t = .look l) (hidle : (r.state t).phase l = .idle)
    (hc : colAt r t l = cOff ∨ colAt r t l = cMid) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (htg : tgt r (t + 1) l = (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).2)
    (hout : (gRule σ (r.posAt t l) (colAt r t l) (viewAt r t l)).1 ∈
      ({cAlign1, cMv1, cAlign1o} : Finset Col)) :
    FLA r x y t l ∧ FLD r x y t₀ t l := by
  clear hk hinj hfat hno hX hidle
  have hent' : Entrants r {x, y} (t + 1) := by rw [hxy]; exact hent
  have W : PhaseCertArrLook.AlW inst r d x y t₀ t := by
    refine PhaseCertArrLook.al_mk hadm hH hWin hent' (fun s h0 hs hex => ?_)
      (fun s hs => hinv s (by omega))
    rcases Nat.lt_or_ge t s with h | h
    · obtain rfl : s = t + 1 := by omega
      exact hA.2.2.2.1.2.2.2.2.2.2.2 hex
    · obtain ⟨-, -, -, -, hD, -⟩ := hH s h0 h
      exact hD.2.2.2.2.2.2.2 hex
  have hPt := (hH t ht le_rfl).2.2.1
  have hlx : l ≠ x := by
    intro h; have := hPt.1; rw [← h] at this
    rcases hc with h' | h' <;> rw [h'] at this <;> exact absurd this (by decide)
  have hly : l ≠ y := by
    intro h; have := hPt.2.1; rw [← h] at this
    rcases hc with h' | h' <;> rw [h'] at this <;> exact absurd this (by decide)
  refine ⟨flc_off_fla_of k inst r d hadm a b x y t₀ t hxy ht hH hWin hinv hent hA l hev hc σ hσ
    htg hout fun i v hil hci hv hl => ?_, c1_fld k inst r d x y t₀ t ht W l hev hlx hly hc σ hσ
    htg hout⟩
  rcases hl with h | ⟨h, h'⟩
  · exact ⟨c1_up_idle k inst r d hadm a b x y t₀ t hxy ht hH hWin hinv hent hA l hev hc σ hσ htg
      hout i v hil hci hv h, c1_up_mv k inst r d x y t₀ t ht W l hev hlx hly hc σ hσ htg hout i v
      hil hci hv h⟩
  · exact c1_eq k inst r d hadm a b x y t₀ t hxy ht hH hWin hinv hent hA l hev hc σ hσ htg hout
      i v hil hci hv h h'

/-- **Caller obligation, fresh-*Look* clearance** (16 Dec 01:30 / 03:1x rulings): the new
reservation of a robot making an idle *Look* at `t` is clear of every held `AlignPath`,
`AlignPathMv` and `DodgePath` path at `t + 1`.  The clause-level witnesses W3999b and W3998
(`ownscratch/lane2/witness_3999b.lean`, `ownscratch/lane1/witness_3998.lean`) show that it does not
follow from the `Win`/`ArrInv` clauses alone: the proof must read the run's views (the AlignSel
`NoMoving` and DodgeSel `NoMovingSide` guards at the selecting *Look*s, with sight of the held path's
robot). -/
theorem fresh_look_clear (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k)
    (x y : Fin k) (t₀ t : ℕ) (hxy : ({x, y} : Finset (Fin k)) = {a, b}) (ht : t₀ ≤ t)
    (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hinv : ∀ s ≤ t + 1, Inv r s)
    (hent : Entrants r {a, b} (t + 1)) (hno : NoEntryRule r {a, b} t)
    (hX : ExpNoDodge r x y (t + 1)) (hA : ArrInv r x y t₀ (t + 1)) :
    FreshLookClear r x y t₀ t := by
  have hent' : Entrants r {x, y} (t + 1) := by rw [hxy]; exact hent
  have W := PhaseCertArrStepWinOff.wo_W hadm hH hWin hent' hX hA
  exact flc_reduce inst r d hadm a b x y t₀ t hxy ht hH hWin hent hno hX hA
    (fun l hev hidle hc σ hσ htg hout => flc_off k inst hk hinj hfat r d hadm a b x y t₀ t hxy ht
      hH hWin hinv hent hno hX hA l hev hidle hc σ hσ htg hout)
    (fun l hev hidle hc => flc_al k inst hk hinj hfat r d hadm a b x y t₀ t hxy ht hH hWin hinv
      hent hno hX hA l hev hidle hc)
    (fun l hev hidle hc => flc_mv1 k inst hk hinj hfat r d hadm a b x y t₀ t hxy ht hH hWin hinv
      hent hno hX hA l hev hidle hc)
    (fun l hev hidle hc => fl_mv23 inst r d hadm x y t₀ t ht W (hWin t ht le_rfl) l hev hidle hc)

/-- Only `move1` and `move2` output `move2`. -/
theorem lp_mv2_src (p : P) (c : Col) (O : Finset (P × Col)) (h : (bRule p c O).1 = cMv2) :
    c = cMv1 ∨ c = cMv2 := by
  rcases PrefreeGeo.al_src p c O (by rw [h]; decide) with g | g | g | g | g | g
  · exfalso
    obtain ⟨-, -, -, hs⟩ := PrefreeGeo.al_off p c O (Or.inl g) (by rw [h]; decide)
    rcases hs with ⟨-, hb⟩ | ⟨-, -, hb | hb⟩ <;> rw [hb] at h <;>
      (dsimp only at h; exact absurd h (by decide))
  · exfalso
    obtain ⟨-, -, -, hs⟩ := PrefreeGeo.al_off p c O (Or.inr g) (by rw [h]; decide)
    rcases hs with ⟨-, hb⟩ | ⟨-, -, hb | hb⟩ <;> rw [hb] at h <;>
      (dsimp only at h; exact absurd h (by decide))
  · exfalso
    rcases PrefreeGeo.al_al1 p c g O with ⟨-, hb⟩ | hb <;> rw [hb] at h <;> dsimp only at h
    · exact absurd h (by decide)
    · rcases g with g | g <;> rw [g] at h <;> exact absurd h (by decide)
  · exact Or.inl g
  · exact Or.inr g
  · exfalso
    subst g
    rcases PrefreeGeo.al_mv3 p O with ⟨-, hb⟩ | hb <;> rw [hb] at h <;>
      (dsimp only at h; exact absurd h (by decide))

/-- **The record of a `move2` robot** `j` at `s`: its `move1` record up to `s'`, at which it stood
at its landing point `Z`; the pivots have been static since, and `j` rises on the segment from `Z`
to `h2 = (c + 3 e, L_p + 1)` of its side `e`. -/
structure M2Rec {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (t₀ : ℕ) (j : Fin k) (m s' s : ℕ) (σ : ℝ) (Z : P) (e : ℝ) : Prop where
  rec1 : MRec r x y t₀ j m s' σ Z
  hs : s' < s
  src : colAt r s' j = cMv1
  atZ : r.posAt s' j = Z
  he : e = 1 ∨ e = -1
  side : 0 < e * (Z 0 - cxAt r x y s)
  pst : ∀ w, s' ≤ w → w ≤ s → r.posAt w x = r.posAt s' x ∧ r.posAt w y = r.posAt s' y
  mono : ∀ w, s' ≤ w → w ≤ s → Z 1 ≤ r.posAt w j 1 ∧ r.posAt w j 1 ≤ r.posAt s j 1
  seg : r.posAt s j ∈ segment ℝ Z !₂[cxAt r x y s + 3 * e, lpY r x t₀ + 1]
  mvz : ∀ z : P, (r.state s).phase j = .moving z →
    z = !₂[cxAt r x y s + 3 * e, lpY r x t₀ + 1]
  idz : (∀ z : P, (r.state s).phase j ≠ .moving z) →
    r.posAt s j = !₂[cxAt r x y s + 3 * e, lpY r x t₀ + 1]

open PhaseCertArrLook PhaseCertArrDodge in
/-- **Every `move2` robot has a record** (window induction over `dg_step`). -/
theorem mv2_rec {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (s : ℕ)
    (h0 : t₀ ≤ s) : s ≤ t → ∀ j, colAt r s j = cMv2 →
      ∃ m s' σ Z e, M2Rec r x y t₀ j m s' s σ Z e := by
  have DW : DgW inst r d x y t₀ t := ⟨W.adm, W.arr, W.win, W.ent, W.h8⟩
  induction s, h0 using Nat.le_induction with
  | base =>
    intro hs j hc
    exfalso
    rcases readyW_cols (W.arr t₀ le_rfl hs).1 j with h | h | h <;> rw [h] at hc <;>
      exact absurd hc (by decide)
  | succ s h0 ih =>
    intro hs j hc
    obtain ⟨hx, hy⟩ := al_pf_step inst r d W.adm
      (W.h8 (s + 1) (by omega) (by omega) ⟨j, by rw [hc]; decide⟩)
    have hcx : cxAt r x y (s + 1) = cxAt r x y s := by unfold cxAt; rw [hx, hy]
    have low : ∀ (m : ℕ) (s' : ℕ) (σ : ℝ) (Z : P), MRec r x y t₀ j m s' σ Z → s' ≤ t →
        Z 1 + 2 < lpY r x t₀ := by
      intro m s' σ Z R hs't
      have hD1 := (W.arr m R.h0 (by have := R.hlt; omega)).2.2.2.2.1.1 j R.om
      rw [R.zy]; rcases hD1 with h | ⟨h, -⟩ <;> linarith
    -- the common step for a robot that was already `move2`
    have step : colAt r s j = cMv2 → r.posAt (s + 1) j ∈ segment ℝ (r.posAt s j)
        (r.posAt (s + 1) j) → (∀ m s' σ Z e, M2Rec r x y t₀ j m s' s σ Z e →
          r.posAt (s + 1) j ∈ segment ℝ (r.posAt s j) !₂[cxAt r x y s + 3 * e, lpY r x t₀ + 1] ∧
          (∀ z : P, (r.state (s + 1)).phase j = .moving z →
            z = !₂[cxAt r x y s + 3 * e, lpY r x t₀ + 1]) ∧
          ((∀ z : P, (r.state (s + 1)).phase j ≠ .moving z) →
            r.posAt (s + 1) j = !₂[cxAt r x y s + 3 * e, lpY r x t₀ + 1])) →
        ∃ m s' σ Z e, M2Rec r x y t₀ j m s' (s + 1) σ Z e := by
      intro hcs _ hstep
      obtain ⟨m, s', σ, Z, e, R⟩ := ih (by omega) j hcs
      obtain ⟨h1, h2, h3⟩ := hstep m s' σ Z e R
      have hlt := R.hs
      have hZ := low m s' σ Z R.rec1 (by omega)
      have hps : r.posAt s j 1 ≤ lpY r x t₀ + 1 := by
        obtain ⟨τ, a, b, hτ⟩ := PhaseCertArrExp.seg_coord R.seg
        rw [hτ 1, dg_v1]; nlinarith
      have hup : r.posAt s j 1 ≤ r.posAt (s + 1) j 1 := by
        obtain ⟨τ, a, b, hτ⟩ := PhaseCertArrExp.seg_coord h1
        rw [hτ 1, dg_v1]; nlinarith
      refine ⟨m, s', σ, Z, e, ⟨R.rec1, by omega, R.src, R.atZ, R.he, by rw [hcx]; exact R.side,
        fun w a b => ?_, fun w a b => ?_, ?_, by rw [hcx]; exact h2, by rw [hcx]; exact h3⟩⟩
      · rcases Nat.lt_or_ge s w with hw | hw
        · obtain rfl : w = s + 1 := by omega
          obtain ⟨p1, p2⟩ := R.pst s hlt.le le_rfl
          exact ⟨hx.trans p1, hy.trans p2⟩
        · exact R.pst w a hw
      · rcases Nat.lt_or_ge s w with hw | hw
        · obtain rfl : w = s + 1 := by omega
          exact ⟨(R.mono s hlt.le le_rfl).1.trans hup, le_rfl⟩
        · exact ⟨(R.mono w a hw).1, (R.mono w a hw).2.trans hup⟩
      · rw [hcx]
        exact (convex_segment _ _).segment_subset R.seg (right_mem_segment ℝ _ _) h1
    rcases dg_step DW s h0 (by omega) j (by rw [hc]; decide) with
      ⟨hcc, hp, h1, h2⟩ | ⟨hcc, z, hz, hon, h1, h2⟩ | ⟨hnm, hp, z, h1, h2, hO⟩
    · refine step (hcc ▸ hc) (right_mem_segment ℝ _ _) fun m s' σ Z e R => ?_
      refine ⟨by rw [hp]; exact left_mem_segment ℝ _ _, fun z hz => R.mvz z (h1 z hz), fun hn => ?_⟩
      rw [hp]; exact R.idz (h2 hn)
    · refine step (hcc ▸ hc) (right_mem_segment ℝ _ _) fun m s' σ Z e R => ?_
      have := R.mvz z hz
      subst this
      exact ⟨hon, h1, h2⟩
    · have hsrc : colAt r s j = cMv1 ∨ colAt r s j = cMv2 := by
        rcases PhaseCertArrStepExpND.nd_col_out inst r d W.adm s j with h | ⟨p, O, h⟩
        · right; rw [← h]; exact hc
        · exact lp_mv2_src p _ O (h.symm.trans hc)
      rw [hc] at hO
      rcases hsrc with hcs | hcs
      · obtain ⟨m, σ, Z, R⟩ := mv_rec W s h0 (by omega) j hcs
        have hZ := R.idz hnm
        rw [hcs] at hO
        rcases hO with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h | h, -⟩ | ⟨-, h, -⟩ | ⟨-, e, he, hes, hze⟩ |
          ⟨h, -⟩ | ⟨h, -⟩
        all_goals try exact absurd h (by decide)
        refine ⟨m, s, σ, Z, e, ⟨R, by omega, hcs, hZ, he, by rw [hcx, ← hZ]; exact hes,
          fun w a b => ?_, fun w a b => ?_, ?_, fun z' hz' => ?_, fun hn => absurd h2 (hn z)⟩⟩
        · rcases Nat.lt_or_ge s w with hw | hw
          · obtain rfl : w = s + 1 := by omega
            exact ⟨hx, hy⟩
          · obtain rfl : w = s := by omega
            exact ⟨rfl, rfl⟩
        · rw [hp, hZ]
          rcases Nat.lt_or_ge s w with hw | hw
          · obtain rfl : w = s + 1 := by omega
            rw [hp, hZ]; exact ⟨le_rfl, le_rfl⟩
          · obtain rfl : w = s := by omega
            rw [hZ]; exact ⟨le_rfl, le_rfl⟩
        · rw [hp, hZ]; exact left_mem_segment ℝ _ _
        · rw [h1 z' hz', hcx]; exact hze
      · refine step hcs (right_mem_segment ℝ _ _) fun m s' σ Z e R => ?_
        have hpz := R.idz hnm
        refine ⟨by rw [hp]; exact left_mem_segment ℝ _ _, fun z' hz' => ?_,
          fun hn => absurd h2 (hn z)⟩
        rw [h1 z' hz']
        rw [hcs] at hO
        rcases hO with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h | h, -⟩ | ⟨-, h, -⟩ | ⟨-, e', he', hes, hze⟩ |
          ⟨-, h, -⟩ | ⟨h, -⟩
        all_goals try exact absurd h (by decide)
        · rw [h]; exact hpz
        · have h3 : 0 < e * (r.posAt s j 0 - cxAt r x y s) := by
            rw [hpz, dg_v0]; rcases R.he with h | h <;> rw [h] <;> norm_num
          rw [hze, PhaseCertPostLookMv.pm_sgn_eq R.he he' h3 hes]

open PhaseCertArrLook PrefreeGeo in
/-- **The held snapshot of an `off`/`mid` robot**: the robot's target is its point, or the snapshot
is a selecting *Look* `m` with no *Compute* since, the pivots and the robot unmoved. -/
theorem lp_held {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (ht : t₀ ≤ t)
    (l : Fin k) (hc : colAt r t l = cOff ∨ colAt r t l = cMid) :
    tgt r t l = r.posAt t l ∨ ∃ m σ, t₀ ≤ m ∧ m < t ∧ (r.ev m = .look l ∧ (r.state m).phase l = .idle) ∧
      (colAt r m l = cOff ∨ colAt r m l = cMid) ∧ (σ = 1 ∨ σ = -1) ∧ r.posAt t l = r.posAt m l ∧
      cxAt r x y m = cxAt r x y t ∧ radAt r x y m = radAt r x y t ∧
      (∀ v, m < v → v < t → r.ev v ≠ .compute l) ∧
      tgt r t l = (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).2 ∧
      (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).1 ∈
        ({cAlign1, cMv1, cAlign1o} : Finset Col) := by
  rcases al_tgt W.adm t l with h | ⟨z, hz, h⟩ | ⟨a, cf, σ, hph, hσ, hp1, hc1, h⟩
  · exact Or.inl h
  · left; rw [h]; exact offmid_pending inst r d W.adm t l z hc hz
  have hg : tgt r t l = (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).2 := by rw [h, hp1, hc1]; rfl
  by_cases hout : (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 ∈
      ({cAlign1, cMv1, cAlign1o} : Finset Col)
  · right
    obtain ⟨-, -, -, -, -, hAH, -⟩ := W.win t ht le_rfl
    obtain ⟨m, h1, h2, hev, hid, hcf, hnc', -, -⟩ := hAH.2 l a cf hph hc ⟨σ, hσ, hout⟩
    have hsince := al_since inst r d W.adm l m hev hid t hnc'
    obtain ⟨-, hpl, hcl⟩ := hsince t h2 le_rfl
    have hcm : colAt r m l = cOff ∨ colAt r m l = cMid := by rw [← hcl]; exact hc
    have hO : gviewF cf l = viewAt r m l := by rw [hcf]; rfl
    have hgg : gRule σ (cf l).1 (cf l).2 (gviewF cf l) =
        gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l) := by rw [hp1, hc1, hO, hpl, hcl]
    have hPF : ∀ u, m < u → u ≤ t → AlPF r x y u := by
      intro u hu hus
      refine al_pf_of (al_piv W u (by omega) (by omega)) fun hx => ?_
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hEN, -⟩ := W.win u (by omega) (by omega)
      obtain ⟨g1, -, g3⟩ := hsince u hu hus
      have := (hEN hx l).2 _ _ g1 (by rw [g3]; exact hcm) σ hσ
      rw [hcf] at hout
      exact this hout
    obtain ⟨a1, b1⟩ := eq_cxc inst r d W.adm x y m t hPF m le_rfl h2.le
    rw [hgg] at hg hout
    exact ⟨m, σ, h1, h2, ⟨hev, hid⟩, hcm, hσ, hpl, a1, b1, hnc', hg, hout⟩
  · left
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hHN, -⟩ := W.win t ht le_rfl
    have h1 := hHN l a cf hph hc σ hσ
    have h2 := al_off_out (flipX σ (cf l).1) (cf l).2 (flipO σ (gviewF cf l))
      (by rw [hc1]; exact hc)
    rw [Finset.mem_union, Finset.mem_union] at h2
    rcases h2 with (h2 | h2) | h2
    · have h3 : (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 = cOff ∨
          (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 = cMid := by
        have h2' : (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 ∈
          ({cOff, cMid, cAlign1, cMv1, cAlign1o} : Finset Col) := h2
        simp only [Finset.mem_insert, Finset.mem_singleton] at h2' hout
        tauto
      rw [hg, offmid_grule_tgt hσ _ _ _ h3, hp1]
    · exact absurd (Finset.mem_union_left _ h2) h1
    · exact absurd (Finset.mem_union_right _ h2) h1

/-- An outward landing point of a robot on side `-s` is on side `-s`. -/
theorem lp_outw {xj Z0 c s : ℝ} (hs : s = 1 ∨ s = -1) (hj : s * (xj - c) < 0)
    (hout : 0 ≤ (xj - c) * (Z0 - xj)) : 0 < -s * (Z0 - c) := by
  rcases hs with rfl | rfl
  · have : 0 ≤ xj - Z0 := by
      by_contra h; push Not at h
      nlinarith [mul_pos (show 0 < c - xj by linarith) (show 0 < Z0 - xj by linarith)]
    linarith
  · have : 0 ≤ Z0 - xj := by
      by_contra h; push Not at h
      nlinarith [mul_pos (show 0 < xj - c by linarith) (show 0 < xj - Z0 by linarith)]
    linarith

open PhaseCertArrLook PhaseCertArrDodge PhaseCertPostLookMv in
/-- **The record of a robot on its way to `h2`** (`move1`, or `move2` still below `L_p - 2`): the
`MRec` up to `s' ≤ t`; after `s'` the robot is between its landing height and `L_p - 2`; centre and
radius constant since its selecting *Look*; its whole reservation is on the side of its selection
point. -/
theorem lp_mvpack {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (ht : t₀ ≤ t)
    (l : Fin k) (hc : colAt r t l = cMv1 ∨ (colAt r t l = cMv2 ∧ r.posAt t l 1 ≤ lpY r x t₀ - 2)) :
    ∃ m s' σ Z, MRec r x y t₀ l m s' σ Z ∧ s' ≤ t ∧
      (∀ w, s' < w → w ≤ t → Z 1 ≤ r.posAt w l 1 ∧ r.posAt w l 1 ≤ lpY r x t₀ - 2) ∧
      (∀ w, m ≤ w → w ≤ t → cxAt r x y w = cxAt r x y t ∧ radAt r x y w = radAt r x y t) ∧
      ∀ s : ℝ, (s = 1 ∨ s = -1) → s * (r.posAt m l 0 - cxAt r x y t) < 0 →
        ∀ q ∈ res r t l, 0 ≤ -s * (q 0 - cxAt r x y t) := by
  have DW : DgW inst r d x y t₀ t := ⟨W.adm, W.arr, W.win, W.ent, W.h8⟩
  -- the reservation from its two ends
  have fin : ∀ s : ℝ, (s = 1 ∨ s = -1) → 0 < -s * (r.posAt t l 0 - cxAt r x y t) →
      (∀ z : P, (r.state t).phase l = .moving z → 0 ≤ -s * (z 0 - cxAt r x y t)) →
      ∀ q ∈ res r t l, 0 ≤ -s * (q 0 - cxAt r x y t) := by
    intro s hs hp hm q hq
    have hns : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> norm_num
    refine fl_seg hp.le ?_ hq
    rcases al_tgt W.adm t l with h | ⟨z, hz, h⟩ | ⟨a, cf, σ, hph, hσ, -, -, h⟩
    · rw [h]; exact hp.le
    · rw [h]; exact hm z hz
    · rw [h]
      exact pm_own DW t ht le_rfl l a cf hph σ hσ (-s) hns hp
        (by rcases hc with h | ⟨h, -⟩ <;> simp [h])
  rcases hc with hc | ⟨hc, hlow⟩
  · obtain ⟨m, σ, Z, R⟩ := mv_rec W t ht le_rfl l hc
    have hmt := R.hlt
    have C : ∀ w, m ≤ w → w ≤ t →
        cxAt r x y w = cxAt r x y t ∧ radAt r x y w = radAt r x y t := by
      intro w h1 h2
      obtain ⟨a1, a2⟩ := R.pst w h1 h2
      exact al_cx r x y (a1.trans R.px.symm) (a2.trans R.py.symm)
    refine ⟨m, t, σ, Z, R, le_rfl, fun w a b => by omega, C, fun s hs hj => ?_⟩
    have ho := R.zout
    rw [(C m le_rfl hmt.le).1] at ho
    have hZ := lp_outw hs hj ho
    have hp : 0 < -s * (r.posAt t l 0 - cxAt r x y t) := by
      have := R.seg t hmt.le le_rfl
      exact lt_of_lt_of_le (lt_min (show 0 < -s * (r.posAt m l 0 - cxAt r x y t) by linarith) hZ)
        (fl_seg (min_le_left _ _) (min_le_right _ _) this)
    exact fin s hs hp (fun z hz => by rw [R.mvz z hz]; exact hZ.le)
  · obtain ⟨m, s', σ, Z, e, R2⟩ := mv2_rec W t ht le_rfl l hc
    have R := R2.rec1
    have hmt := R.hlt
    have hst := R2.hs
    have C : ∀ w, m ≤ w → w ≤ t →
        cxAt r x y w = cxAt r x y t ∧ radAt r x y w = radAt r x y t := by
      intro w h1 h2
      have pp : ∀ w, m ≤ w → w ≤ t →
          r.posAt w x = r.posAt s' x ∧ r.posAt w y = r.posAt s' y := by
        intro w h1 h2
        rcases le_or_gt w s' with h | h
        · obtain ⟨a1, a2⟩ := R.pst w h1 h
          exact ⟨a1.trans R.px.symm, a2.trans R.py.symm⟩
        · exact R2.pst w h.le h2
      obtain ⟨a1, a2⟩ := pp w h1 h2
      obtain ⟨b1, b2⟩ := pp t (by omega) le_rfl
      exact al_cx r x y (a1.trans b1.symm) (a2.trans b2.symm)
    refine ⟨m, s', σ, Z, R, hst.le, fun w a b => ?_, C, fun s hs hj => ?_⟩
    · obtain ⟨h1, h2⟩ := R2.mono w a.le b
      exact ⟨h1, h2.trans hlow⟩
    have ho := R.zout
    rw [(C m le_rfl (by omega)).1] at ho
    obtain ⟨hes, hp⟩ := lp_mvside hs R2.he hj ho rfl R2.side R2.seg
    obtain ⟨-, hh⟩ := lp_mvside hs R2.he hj ho rfl R2.side (right_mem_segment ℝ _ _)
    rw [hes] at hp hh
    refine fin s hs hp (fun z hz => ?_)
    rw [R2.mvz z hz, hes]; exact hh.le

open PhaseCertArrLook in
/-- **A selector on its first leg against a robot on its way to `h2`**: both selected on one line
(or the dodger landed there first, `lp_opp_at`), the selector is at least `R` out with output
`align1`, and the dodger's whole reservation is on the other side. -/
theorem lp_sel_mv {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (ht : t₀ ≤ t)
    (i l : Fin k) (hil : i ≠ l) (si v : ℕ) (σi : ℝ) (Ri : ERec r x y t₀ i si v σi) (hvt : v ≤ t)
    (Li : ∀ w, v < w → w ≤ t → (colAt r w i = cAlign1 ∨ colAt r w i = cAlign1o) ∧
      r.posAt w i ∈ segment ℝ (r.posAt si i) (eTgt r σi si i))
    (hlx : l ≠ x) (hly : l ≠ y)
    (hc : colAt r t l = cMv1 ∨ (colAt r t l = cMv2 ∧ r.posAt t l 1 ≤ lpY r x t₀ - 2)) :
    colAt r (v + 1) i = cAlign1 ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      radAt r x y t ≤ s * (r.posAt si i 0 - cxAt r x y t) ∧
      ∀ q ∈ res r t l, 0 ≤ -s * (q 0 - cxAt r x y t) := by
  obtain ⟨m, s', σ, Z, R, hs't, hlow, C, hres⟩ := lp_mvpack W ht l hc
  suffices H : colAt r (v + 1) i = cAlign1 ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      radAt r x y t ≤ s * (r.posAt si i 0 - cxAt r x y t) ∧
      s * (r.posAt m l 0 - cxAt r x y t) < 0 by
    obtain ⟨o, s, hs, h1, h2⟩ := H
    exact ⟨o, s, hs, h1, hres s hs h2⟩
  have hsi0 := Ri.h0
  have hsiv := Ri.hlt
  have hm0 := R.h0
  have hms := R.hlt
  have hgi := Ri.high
  have hR7 := al_rad W t ht le_rfl
  have Holdi := eq_hold W si Ri.h0 (by omega) i Ri.om σi Ri.hσ (lp_out Ri)
  have hTi := (eq_tgt_xy r Ri.hσ si i).1
  have Hi : ∀ w, t₀ ≤ w → w ≤ t →
      r.posAt si i 1 ≤ r.posAt w i 1 ∧ r.posAt w i 1 ≤ r.posAt si i 1 + 3 := by
    intro w h1 h2
    rcases le_or_gt w v with h | h
    · rcases le_or_gt w si with h' | h'
      · rw [Holdi w h1 h']; constructor <;> linarith
      · rw [Ri.still w h'.le h]; constructor <;> linarith
    · obtain ⟨a1, a2, -⟩ := hs_seg hTi (Li w h h2).2
      exact ⟨a1, a2⟩
  have hgl : r.posAt m l 1 + 5 < lpY r x t₀ := by
    rcases (W.arr m hm0 (by omega)).2.2.2.2.1.1 l R.om with h | ⟨h, -⟩ <;> linarith
  have hge : r.posAt si i 1 ≤ r.posAt m l 1 := by
    rcases al_low W m hm0 (by omega) l R.hσ R.two R.sec i with h | h
    · exact (Hi m hm0 (by omega)).1.trans h
    · linarith [(Hi m hm0 (by omega)).2]
  have hne : si ≠ m := by
    intro h; have h1 := R.look; rw [← h, Ri.look] at h1; injection h1 with h1; exact hil h1
  have hlsi := al_low W si hsi0 (by omega) i Ri.hσ Ri.two Ri.sec l
  have hsis : si ≤ s' := by
    by_contra h
    push Not at h
    obtain ⟨a, b⟩ := hlow si h (by omega)
    rw [R.zy] at a
    rcases hlsi with h' | h' <;> linarith
  have PFi : ∀ w, si < w → w ≤ t → AlPF r x y w := by
    intro w h1 h2
    rcases le_or_gt w v with h | h
    · exact Ri.pf w h1 h
    · refine W.h8 w (by omega) (by omega) ⟨i, ?_⟩
      rcases (Li w h h2).1 with h | h <;> rw [h] <;> decide
  obtain ⟨hcsi, hrsi⟩ := eq_cxc inst r d W.adm x y si t PFi si le_rfl (by omega)
  obtain ⟨hcm, hrm⟩ := C m le_rfl (by omega)
  -- both on one line at `si`
  have one : r.posAt si l = r.posAt m l → r.posAt m l 1 = r.posAt si i 1 →
      colAt r (v + 1) i = cAlign1 ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      radAt r x y t ≤ s * (r.posAt si i 0 - cxAt r x y t) ∧
      s * (r.posAt m l 0 - cxAt r x y t) < 0 := by
    intro hp hy
    obtain ⟨e, z, Si⟩ := er_sel W Ri (by omega)
    exact (ln_dodge W i l hil.symm si s' m hsi0 Si R (by omega) hsis hne.symm hp hy
      (fun w a b => PFi w a (by omega))).elim
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hwm : colAt r m l ∈ waitingCol := by rcases R.om with h | h <;> rw [h] <;> decide
    rcases lp_rec (lp_mono W m (by omega)) l hlx hly hwm with ⟨u, hu⟩ | ⟨-, hp⟩
    · obtain ⟨sl, σl, Rl⟩ := eq_rec W l u hu.1 (by have := hu.2.1; omega) hu.2.2.1
      obtain ⟨-, oi, ol, Cl, -, s, hs, hiR, hlR⟩ := lp_opp_at W i l hil si v σi Ri hvt Li hlx hly m
        (by omega) hlt.le hwm u sl σl hu Rl
      have hns : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> norm_num
      have hslu := Rl.hlt
      obtain ⟨-, hlp, -⟩ := lp_land (lp_mono W m (by omega)) l hlx hly hwm u sl σl hu Rl ol _ _
        (-s) hns hR7 (fun w h1 h2 => Cl w (by omega) (by omega)) hlR m hu.2.1 le_rfl
      exact ⟨oi, s, hs, hiR, by linarith⟩
    · have hp' := hp si hsi0 hlt.le
      refine one hp' (le_antisymm ?_ hge)
      rw [hp'] at hlsi
      rcases hlsi with h | h <;> linarith
  · obtain ⟨a1, a2, a3⟩ := hs_seg R.zy (R.seg si hgt.le hsis)
    have h1 : r.posAt si l 1 ≤ r.posAt si i 1 := by
      rcases hlsi with h | h <;> linarith
    exact one (a3 (le_antisymm (by linarith) a1)) (by linarith)

open PhaseCertArrLook PrefreeGeo in
/-- **A selector on its first leg against a waiting robot** `l` (`off`, `mid`, aligning): every
point `q` of `l`'s reservation at `t` is at or below the selector's level, or the selector is at
least `R` out with output `align1` and `q` is on the other side. -/
theorem lp_sel_wait {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (ht : t₀ ≤ t)
    (i l : Fin k) (hil : i ≠ l) (si v : ℕ) (σi : ℝ) (Ri : ERec r x y t₀ i si v σi) (hvt : v ≤ t)
    (Li : ∀ w, v < w → w ≤ t → (colAt r w i = cAlign1 ∨ colAt r w i = cAlign1o) ∧
      r.posAt w i ∈ segment ℝ (r.posAt si i) (eTgt r σi si i))
    (hlx : l ≠ x) (hly : l ≠ y) (hw : colAt r t l ∈ waitingCol) :
    ∀ q ∈ res r t l, q 1 ≤ r.posAt si i 1 ∨ (colAt r (v + 1) i = cAlign1 ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ radAt r x y t ≤ s * (r.posAt si i 0 - cxAt r x y t) ∧
        0 ≤ -s * (q 0 - cxAt r x y t)) := by
  have hsi0 := Ri.h0
  have hsiv := Ri.hlt
  have hgi := Ri.high
  have hR7 := al_rad W t ht le_rfl
  rcases lp_rec W l hlx hly hw with ⟨u, hu⟩ | ⟨hoff, hp⟩
  · -- `l` executed a selection
    obtain ⟨sl, σl, Rl⟩ := eq_rec W l u hu.1 hu.2.1 hu.2.2.1
    obtain ⟨-, oi, ol, Cl, -, s, hs, hiR, hlR⟩ := lp_opp W i l hil si v σi Ri hvt Li hlx hly hw
      u sl σl hu Rl
    have hns : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> norm_num
    have hslu := Rl.hlt
    have hut := hu.2.1
    obtain ⟨hno, hlp, hlm⟩ := lp_land W l hlx hly hw u sl σl hu Rl ol _ _ (-s) hns hR7
      (fun w h1 h2 => Cl w (by omega) h2) hlR t hu.2.1 le_rfl
    have htg : 0 ≤ -s * (tgt r t l 0 - cxAt r x y t) := by
      rcases al_tgt W.adm t l with h | ⟨z, hz, h⟩ | ⟨a, cf, σ, hph, hσ, -, -, h⟩
      · rw [h]; linarith
      · rw [h]; linarith [hlm z hz]
      · have h' : tgt r t l = (gRule σ (r.posAt t l) (colAt r t l) (gviewF cf l)).2 := h
        have omc : (colAt r t l = cOff ∨ colAt r t l = cMid) →
            0 ≤ -s * (tgt r t l 0 - cxAt r x y t) := by
          intro hc
          rcases lp_held W ht l hc with h1 | ⟨m, σ', hm0, hmt, hev, hcm, hσ', hpm, hcxm, -, hnc,
            htm, hout⟩
          · rw [h1]; linarith
          · have hum : u < m := by
              rcases lt_trichotomy u m with h | h | h
              · exact h
              · exfalso
                have := hu.2.2.1.1; rw [h, hev.1] at this; cases this
              · exact absurd hu.2.2.1.1 (hnc u h hu.2.1)
            have hu' : SelRecE r t₀ m l u :=
              ⟨hu.1, hum, hu.2.2.1, fun v' a b => hu.2.2.2 v' a (by omega)⟩
            have := (lp_lean (lp_mono W m hmt.le) hm0 l hcm σ' hσ' hout u sl σl hu' Rl).2 (-s) hns
              (by rw [← hpm, hcxm]; linarith)
            rw [← hpm, hcxm] at this
            rw [htm, hpm.symm]
            linarith
        rcases lp_wait _ hw with hc | hc | hc | hc | hc
        · exact omc (Or.inl hc)
        · exact omc (Or.inr hc)
        · rw [hc] at h'
          rcases lp_half W t ht le_rfl l a cf hph hc σ hσ with h2 | ⟨p, hpp, hsd, h2⟩
          · rw [h', h2]; linarith
          · have := eq_side_R hns (by linarith) (by linarith) (eq_piv_R r x y t p hpp) hsd
            rw [h', h2, PhaseCertArrDodge.dg_v0]; linarith
        · exact absurd hc hno
        · rw [hc] at h'
          rw [h', fl_gfix hσ _ _ _ (congrArg Prod.snd (PhaseCertArrStepWinOff.sh_al2 _ _))]
          linarith
    intro q hq
    right
    exact ⟨oi, s, hs, hiR, fl_seg (by linarith) htg hq⟩
  · -- `l` has never left `off`/`mid`
    have hc := hoff t ht le_rfl
    have hl5 : r.posAt t l 1 + 5 < lpY r x t₀ := by
      rcases (W.arr t ht le_rfl).2.2.2.2.1.1 l hc with h | ⟨h, -⟩ <;> linarith
    have hle : r.posAt t l 1 ≤ r.posAt si i 1 := by
      have := al_low W si hsi0 (by omega) i Ri.hσ Ri.two Ri.sec l
      rw [hp si hsi0 (by omega)] at this
      rcases this with h | h <;> linarith
    rcases lp_held W ht l hc with h1 | ⟨m, σ, hm0, hmt, hev, hcm, hσ, hpm, hcxm, hrm, hnc, htm, hout⟩
    · intro q hq
      left
      have : q ∈ segment ℝ (r.posAt t l) (r.posAt t l) := by unfold res at hq; rwa [h1] at hq
      rw [segment_same] at this
      rw [Set.mem_singleton_iff.1 this]; exact hle
    -- a held selecting *Look* at `m`
    have hb : (bRule (flipX σ (r.posAt m l)) (colAt r m l) (flipO σ (viewAt r m l))).1 ∈
        dodgeFam := by
      have h : (bRule (flipX σ (r.posAt m l)) (colAt r m l) (flipO σ (viewAt r m l))).1 ∈
          ({cAlign1, cMv1, cAlign1o} : Finset Col) := hout
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h <;> rw [h] <;> decide
    obtain ⟨hT, hlow, hsec, hr⟩ := al_off _ _ _ hcm hb
    have hTi := (eq_tgt_xy r Ri.hσ si i).1
    have Holdi := eq_hold W si Ri.h0 (by omega) i Ri.om σi Ri.hσ (lp_out Ri)
    -- `i` at `m`: at its selection point, on `l`'s line
    have hmi : r.posAt m i = r.posAt si i ∧ r.posAt t l 1 = r.posAt si i 1 := by
      have hlo := al_low W m hm0 hmt.le l hσ hT hsec i
      rw [← hpm] at hlo
      rcases le_or_gt m v with h | h
      · have e : r.posAt m i = r.posAt si i := by
          rcases le_or_gt m si with h' | h'
          · exact Holdi m hm0 h'
          · exact Ri.still m h'.le h
        refine ⟨e, le_antisymm hle ?_⟩
        rw [e] at hlo
        rcases hlo with h | h <;> linarith
      · obtain ⟨a1, a2, a3⟩ := hs_seg hTi (Li m h hmt.le).2
        rcases hlo with h' | h'
        · exact ⟨a3 (by linarith), by linarith⟩
        · linarith
    obtain ⟨hmi, hy⟩ := hmi
    have hpsi := hp si hsi0 (by omega)
    have PFi : ∀ w, si < w → w ≤ t → AlPF r x y w := by
      intro w h1 h2
      rcases le_or_gt w v with h | h
      · exact Ri.pf w h1 h
      · refine W.h8 w (by omega) (by omega) ⟨i, ?_⟩
        rcases (Li w h h2).1 with h | h <;> rw [h] <;> decide
    obtain ⟨hcsi, hrsi⟩ := eq_cxc inst r d W.adm x y si t PFi si le_rfl (by omega)
    have key : colAt r (v + 1) i = cAlign1 ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        radAt r x y t ≤ s * (r.posAt si i 0 - cxAt r x y t) ∧
        0 ≤ -s * (r.posAt t l 0 - cxAt r x y t) ∧ 0 ≤ -s * (tgt r t l 0 - cxAt r x y t) := by
      have hss := sq_sigma hσ
      obtain ⟨-, hcxv, -⟩ := al_view W m hm0 hmt.le l hσ hT
      have htm' : tgt r t l = flipX σ (bRule (flipX σ (r.posAt m l)) (colAt r m l)
        (flipO σ (viewAt r m l))).2 := htm
      have hsm : si ≠ m := by
        intro h; have h1 := Ri.look; rw [h, hev.1] at h1; injection h1 with h1; exact hil h1.symm
      obtain ⟨ei, zi, Si⟩ := er_sel W Ri (by omega)
      have Hl := ln_held W l m t hm0 le_rfl hev.1 hev.2 hnc σ hσ hcm hout
      rcases hr with ⟨-, hrule⟩ | ⟨-, -, hrule⟩
      · exfalso
        have ho : (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).1 = cMv1 := by
          rw [gRule_eq]; exact congrArg Prod.fst hrule
        rcases lt_or_gt_of_ne hsm with h | h
        · exact ln_dodge_lt W i l hil.symm si m hsi0 h hmt.le Si hcm σ hσ ho (hpsi.trans hpm)
            (by rw [hpsi]; exact hy) (fun w a b => PFi w a (by omega))
        · exact Si.nd l ((Hl si h (by omega)).1 ho)
      · have ho : (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).1 = cAlign1 ∨
            (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).1 = cAlign1o := by
          rw [gRule_eq]
          rcases hrule with h | h
          · exact Or.inl (congrArg Prod.fst h)
          · exact Or.inr (congrArg Prod.fst h)
        obtain ⟨el, Sl⟩ := ln_sel W m hm0 hmt.le l hcm σ hσ ho
        obtain ⟨o, s, hs, h1, h2⟩ : colAt r (v + 1) i = cAlign1 ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
            radAt r x y t ≤ s * (r.posAt si i 0 - cxAt r x y t) ∧
            radAt r x y t ≤ -s * (r.posAt m l 0 - cxAt r x y t) := by
          rcases lt_or_gt_of_ne hsm with h | h
          · obtain ⟨o, -, g⟩ := ln_two W i l hil si m hsi0 (by omega) hm0 hmt.le hcm Si Sl
              (er_act Ri m h (fun h' => by
                rcases (Li m h' hmt.le).1 with g | g <;> rw [g] <;> decide))
              (by rw [← hpm]; exact hy.symm) hmi (hpsi.trans hpm) _ _ hcsi hcxm hrm
            exact ⟨o, g⟩
          · obtain ⟨-, o, s, hs, g1, g2⟩ := ln_two W l i hil.symm m si hm0 hmt.le hsi0 (by omega)
              Ri.om Sl Si ((Hl si h (by omega)).2.1 ho) (by rw [← hpm]; exact hy) (hpsi.trans hpm)
              hmi _ _ hcxm hcsi hrsi
            exact ⟨o, -s, by rcases hs with h | h <;> rw [h] <;> norm_num, g2, by
              rw [neg_neg]; exact g1⟩
        rw [← hpm] at h2
        refine ⟨o, s, hs, h1, by linarith, ?_⟩
        have hA := al_align_pm (flipX σ (r.posAt m l)) (flipO σ (viewAt r m l))
        obtain ⟨u1, u2⟩ := al_up (flipX σ (r.posAt m l)) (flipO σ (viewAt r m l)) _ hA
        rw [flip_apply0] at u1 u2
        have hsh := al_shift hσ hA u1 u2
        have hT0 : |tgt r t l 0 - r.posAt t l 0| ≤ 5 / 4 := by
          rw [htm', hpm]
          rcases hrule with h | h <;> rw [h, flip_apply0] <;> exact hsh
        have := abs_le.1 hT0
        rcases hs with rfl | rfl <;> linarith [this.1, this.2]
    obtain ⟨o, s, hs, h1, h2, h3⟩ := key
    intro q hq
    right
    exact ⟨o, s, hs, h1, fl_seg h2 h3 hq⟩

open PhaseCertArrLook PhaseCertArrDodge in
/-- **The half-window path of a selector is clear of every reservation** (stale *Compute*
clearance, aligner part): `i` is on its first leg up to `t` (or computes its selection at `t`).
Its path to the half window, at height `g + 3`, is more than `2` from every reservation at `t`:
pivots, arc robots and dodgers above `L_p - 2` by height, robots at or below level `g` by height,
and all other robots because they are on the other side of the centre line. -/
theorem lp_clear {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (ht : t₀ ≤ t)
    (i l : Fin k) (hil : i ≠ l) (si v : ℕ) (σi : ℝ) (Ri : ERec r x y t₀ i si v σi) (hvt : v ≤ t)
    (Li : ∀ w, v < w → w ≤ t → (colAt r w i = cAlign1 ∨ colAt r w i = cAlign1o) ∧
      r.posAt w i ∈ segment ℝ (r.posAt si i) (eTgt r σi si i))
    (p : Fin k) (hp : p = x ∨ p = y)
    (hside : AlSideAt (eTgt r σi si i 0) (cxAt r x y t) (colAt r (v + 1) i) (r.posAt t p 0)) :
    ∀ z ∈ segment ℝ (eTgt r σi si i) !₂[(r.posAt t p 0 + cxAt r x y t) / 2, eTgt r σi si i 1],
      ∀ q ∈ res r t l, 2 < dist z q := by
  intro z hz q hq
  have hgi := Ri.high
  have hR7 := al_rad W t ht le_rfl
  obtain ⟨hT1, hT0⟩ := eq_tgt_xy r Ri.hσ si i
  have hz1 : z 1 = r.posAt si i 1 + 3 := c2_seg_h hT1 (by rw [dg_v1, hT1]) hz
  have hdy := fl_dy z q
  have low : q 1 ≤ r.posAt si i 1 → 2 < dist z q := fun h => by
    have : 2 < |z 1 - q 1| := by rw [abs_of_pos (by linarith)]; linarith
    linarith
  have high : lpY r x t₀ - 2 ≤ q 1 → 2 < dist z q := fun h => by
    have : 2 < |z 1 - q 1| := by rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
    linarith
  have opp : colAt r (v + 1) i = cAlign1 → ∀ s : ℝ, (s = 1 ∨ s = -1) →
      radAt r x y t ≤ s * (r.posAt si i 0 - cxAt r x y t) →
      0 ≤ -s * (q 0 - cxAt r x y t) → 2 < dist z q := by
    intro o s hs h1 h2
    rw [o] at hside
    have hiT : radAt r x y t - 5 / 4 ≤ s * (eTgt r σi si i 0 - cxAt r x y t) := by
      have := abs_le.1 hT0; rcases hs with rfl | rfl <;> linarith [this.1, this.2]
    have hpR := eq_side_R hs (by linarith) (by linarith) (eq_piv_R r x y t p hp) hside
    have hz' : radAt r x y t / 2 ≤ s * (z 0 - cxAt r x y t) := by
      refine fl_seg (by linarith) ?_ hz
      rw [dg_v0]; linarith
    have hd := PhaseCertPostLookMv.pm_dx hs z q
    linarith
  obtain ⟨-, -, hPt, hRt, hD, -⟩ := W.arr t ht le_rfl
  by_cases hlx : l = x
  · subst hlx
    exact high (by have := fl_res_hi r t l (lpY r l t₀) hPt.2.2.1.ge hPt.2.2.2.2.2.2.1.ge q hq; linarith)
  by_cases hly : l = y
  · subst hly
    exact high (by have := fl_res_hi r t l (lpY r x t₀) hPt.2.2.2.1.ge hPt.2.2.2.2.2.2.2.ge q hq; linarith)
  by_cases hw : colAt r t l ∈ waitingCol
  · rcases lp_sel_wait W ht i l hil si v σi Ri hvt Li hlx hly hw q hq with h | ⟨o, s, hs, h1, h2⟩
    · exact low h
    · exact opp o s hs h1 h2
  by_cases hm : colAt r t l = cMv1 ∨ (colAt r t l = cMv2 ∧ r.posAt t l 1 ≤ lpY r x t₀ - 2)
  · obtain ⟨o, s, hs, h1, h2⟩ := lp_sel_mv W ht i l hil si v σi Ri hvt Li hlx hly hm
    exact opp o s hs h1 (h2 q hq)
  -- the robots of the upper part
  push Not at hm
  have hcl : colAt r t l = cMv2 ∨ colAt r t l = cMv3 ∨ colAt r t l = cMv4 ∨ colAt r t l = cVertex ∨
      colAt r t l = cEmove := by
    have : ∀ c : Col, c ∈ restFam → c ∉ waitingCol → c ≠ cMv1 →
        c = cMv2 ∨ c = cMv3 ∨ c = cMv4 ∨ c = cVertex ∨ c = cEmove := by decide
    exact this _ (hRt.1 l hlx hly) hw hm.1
  have hy : lpY r x t₀ - 2 < r.posAt t l 1 := by
    rcases hcl with h | h | h | h | h
    · exact hm.2 h
    · linarith [(hD.2.2.2.2.2.1 l h).1]
    · linarith [(hD.2.2.2.2.2.2.1 l h).1]
    · linarith [hRt.2.2.1 l (by rw [h]; decide)]
    · linarith [hRt.2.2.1 l (by rw [h]; decide)]
  exact high (fl_res_hi r t l _ hy.le (al_high W t ht le_rfl l hcl hy).le q hq)

open PhaseCertArrLook PrefreeGeo in
/-- **Stale *Compute* clearance, aligner part** (PROVED): after the *Compute* at `t` that makes `i`
move with colour `align1`/`align1o`, its path from the new target to the half window is clear of
every other reservation.  The *Compute* executes a held selection (then the record has `v = t`) or
keeps the colour of an idle aligner; the target is the landing point `eTgt` in both cases
(`eq_rec_le`, `eq_stay`), and `lp_clear` applies at `t`. -/
theorem stale_al {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (ht : t₀ ≤ t) :
    ∀ i (w : P), r.ev t = .compute i →
      (colAt r (t + 1) i = cAlign1 ∨ colAt r (t + 1) i = cAlign1o) →
      (r.state (t + 1)).phase i = .moving w → ∀ p, (p = x ∨ p = y) →
      AlSideAt (w 0) (cxAt r x y (t + 1)) (colAt r (t + 1) i) (r.posAt (t + 1) p 0) → ∀ l, l ≠ i →
      ∀ z ∈ segment ℝ w !₂[(r.posAt (t + 1) p 0 + cxAt r x y (t + 1)) / 2, w 1],
        ∀ q ∈ res r (t + 1) l, 2 ≤ dist z q ∧
          ((z = w ∧ q = r.posAt (t + 1) l) ∨ 2 < dist z q) := by
  intro i w hev hcol hph p hp hside l hli z hz q hq
  have hP := W.h8 (t + 1) (by omega) le_rfl ⟨i, by rcases hcol with h | h <;> rw [h] <;> decide⟩
  obtain ⟨hx, hy⟩ := al_pf_step inst r d W.adm hP
  have hcx : cxAt r x y (t + 1) = cxAt r x y t := by unfold cxAt; rw [hx, hy]
  have hpp : r.posAt (t + 1) p = r.posAt t p := by rcases hp with h | h <;> rw [h] <;> assumption
  have hq' : q ∈ res r t l := (si_res_step r t l (fun h => by rw [hev] at h; cases h.1)).1 hq
  rw [hcx, hpp] at hside hz
  -- the record of `i`
  have hrec : ∃ si v σi, ERec r x y t₀ i si v σi ∧ v ≤ t ∧
      (∀ w, v < w → w ≤ t → (colAt r w i = cAlign1 ∨ colAt r w i = cAlign1o) ∧
        r.posAt w i ∈ segment ℝ (r.posAt si i) (eTgt r σi si i)) ∧
      colAt r (v + 1) i = colAt r (t + 1) i ∧ w = eTgt r σi si i := by
    rcases al_rstep inst r d W.adm t i with ⟨-, hc1, hph1⟩ | ⟨h, -⟩ |
      ⟨-, a, cf, hph0, hp1, hcp, hcc, σ, hσ, hcn, hpn⟩ | ⟨z', q', h, -⟩ | ⟨z', h, -⟩
    · -- no change is impossible for a *Compute*, but the record covers it
      have hci : colAt r t i = cAlign1 ∨ colAt r t i = cAlign1o := by rw [← hc1]; exact hcol
      obtain ⟨v, hv, -⟩ := c2_height (win_selHist (W.win t ht le_rfl)) i hci
      obtain ⟨si, σi, Ri⟩ := eq_rec W i v hv.1 hv.2.1 hv.2.2.1
      have hvt := hv.2.1
      have Pi := eq_persist inst r d W.adm i v hv hci
      have PathI := eq_path inst r d W.adm i v t (colAt r t i) hci (eTgt r σi si i) Ri.mv Pi
      refine ⟨si, v, σi, Ri, hvt.le, fun w h1 h2 => ⟨by rw [Pi w h1 h2]; exact hci, ?_⟩, ?_, ?_⟩
      · have := (PathI w h1 h2).1; rwa [Ri.pos1] at this
      · rw [Pi (v + 1) (by omega) (by omega), hc1]
      · exact (PathI t hvt le_rfl).2.1 w (hph1.symm.trans hph)
    · rw [hev] at h; cases h
    · rw [hcp, hcc] at hcn hpn
      have hwt : w = (gRule σ (r.posAt t i) (colAt r t i) (gviewF cf i)).2 := by
        rw [hpn] at hph; injection hph with h; exact h.symm
      have hdf : (bRule (flipX σ (r.posAt t i)) (colAt r t i) (flipO σ (gviewF cf i))).1 ∈
          dodgeFam := by
        have e : colAt r (t + 1) i =
          (bRule (flipX σ (r.posAt t i)) (colAt r t i) (flipO σ (gviewF cf i))).1 := hcn
        rw [← e]; rcases hcol with h | h <;> rw [h] <;> decide
      have exec : (colAt r t i = cOff ∨ colAt r t i = cMid) →
          ∃ si v σi, ERec r x y t₀ i si v σi ∧ v ≤ t ∧
            (∀ w, v < w → w ≤ t → (colAt r w i = cAlign1 ∨ colAt r w i = cAlign1o) ∧
              r.posAt w i ∈ segment ℝ (r.posAt si i) (eTgt r σi si i)) ∧
            colAt r (v + 1) i = colAt r (t + 1) i ∧ w = eTgt r σi si i := fun hom => by
        obtain ⟨si, σi, Ri⟩ := eq_rec_le W i t ht le_rfl ⟨hev, hom, hcol⟩
        have e := Ri.mv
        rw [hph] at e; injection e with e
        exact ⟨si, t, σi, Ri, le_rfl, fun w h1 h2 => by omega, rfl, e⟩
      have hcn' : colAt r (t + 1) i =
          (bRule (flipX σ (r.posAt t i)) (colAt r t i) (flipO σ (gviewF cf i))).1 := hcn
      rcases al_src _ _ _ hdf with h | h | hci | h | h | h
      · exact exec (Or.inl h)
      · exact exec (Or.inr h)
      · have hsame : colAt r (t + 1) i = colAt r t i := by
          rcases al_al1 (flipX σ (r.posAt t i)) _ hci (flipO σ (gviewF cf i)) with ⟨-, hb⟩ | hb
          · exfalso; rw [hb] at hcn'; dsimp only at hcn'
            rcases hcol with h | h <;> rw [h] at hcn' <;> exact absurd hcn' (by decide)
          · rw [hb] at hcn'; exact hcn'
        obtain ⟨v, hv, -⟩ := c2_height (win_selHist (W.win t ht le_rfl)) i hci
        obtain ⟨si, σi, Ri⟩ := eq_rec W i v hv.1 hv.2.1 hv.2.2.1
        have hvt := hv.2.1
        have Pi := eq_persist inst r d W.adm i v hv hci
        have PathI := eq_path inst r d W.adm i v t (colAt r t i) hci (eTgt r σi si i) Ri.mv Pi
        refine ⟨si, v, σi, Ri, hvt.le, fun w h1 h2 => ⟨by rw [Pi w h1 h2]; exact hci, ?_⟩, ?_, ?_⟩
        · have := (PathI w h1 h2).1; rwa [Ri.pos1] at this
        · rw [Pi (v + 1) (by omega) (by omega), hsame]
        · rw [hwt, eq_stay hσ _ _ hci _ (hcn.symm.trans hsame)]
          exact (PathI t hvt le_rfl).2.2 fun z hz => by rw [hph0] at hz; cases hz
      all_goals
        exfalso
        rw [h] at hcn'
        first
        | rcases al_mv1 (flipX σ (r.posAt t i)) (flipO σ (gviewF cf i)) with ⟨-, hb⟩ | hb <;>
            rw [hb] at hcn' <;> dsimp only at hcn' <;> rcases hcol with h' | h' <;>
            rw [h'] at hcn' <;> exact absurd hcn' (by decide)
        | rcases al_mv2 (flipX σ (r.posAt t i)) (flipO σ (gviewF cf i)) with ⟨-, hb⟩ | hb <;>
            rw [hb] at hcn' <;> dsimp only at hcn' <;> rcases hcol with h' | h' <;>
            rw [h'] at hcn' <;> exact absurd hcn' (by decide)
        | rcases al_mv3 (flipX σ (r.posAt t i)) (flipO σ (gviewF cf i)) with ⟨-, hb⟩ | hb <;>
            rw [hb] at hcn' <;> dsimp only at hcn' <;> rcases hcol with h' | h' <;>
            rw [h'] at hcn' <;> exact absurd hcn' (by decide)
    · rw [hev] at h; cases h
    · rw [hev] at h; cases h
  obtain ⟨si, v, σi, Ri, hvt, Li, hcv, hw⟩ := hrec
  subst hw
  rw [← hcv] at hside
  have := lp_clear W ht i l (Ne.symm hli) si v σi Ri hvt Li p hp hside z hz q hq'
  exact ⟨this.le, Or.inr this⟩

/-- **`LandLow`**: an `off`/`mid` robot that showed another colour since `t₀` is at least `7 / 2`
from the centre line (from the centre of the anchor during an expansion).  The lower companion of
`LandBox`; derived from the window by induction (`lp_landLow`), not a clause of `Win`. -/
def LandLow {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (a b : Fin k)
    (t₀ t : ℕ) : Prop :=
  (¬ (colAt r t a ∈ expFam ∨ colAt r t b ∈ expFam) →
    ∀ l, (colAt r t l = cOff ∨ colAt r t l = cMid) →
      (∃ s, t₀ ≤ s ∧ s ≤ t ∧ ¬ (colAt r s l = cOff ∨ colAt r s l = cMid)) →
      7 ≤ 2 * |r.posAt t l 0 - cxAt r a b t|) ∧
  ((colAt r t a ∈ expFam ∨ colAt r t b ∈ expFam) → ∀ c R e : ℝ, ExpAnchor r a b t₀ t c R e →
    ∀ l, (colAt r t l = cOff ∨ colAt r t l = cMid) →
      (∃ s, t₀ ≤ s ∧ s ≤ t ∧ ¬ (colAt r s l = cOff ∨ colAt r s l = cMid)) →
      7 ≤ 2 * |r.posAt t l 0 - c|)

open PhaseCertArrLook PhaseCertArrDodge PrefreeGeo in
/-- **The horizontal move ends exactly at half a radius** (window induction): the target of a
moving `align2` robot, and the position of one at rest, is `R / 2` from the centre line. -/
theorem lp_al2 {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (s : ℕ)
    (h0 : t₀ ≤ s) : s ≤ t → ∀ l, colAt r s l = cAlign2 →
      (∀ z : P, (r.state s).phase l = .moving z → 2 * |z 0 - cxAt r x y s| = radAt r x y s) ∧
      ((∀ z : P, (r.state s).phase l ≠ .moving z) →
        2 * |r.posAt s l 0 - cxAt r x y s| = radAt r x y s) := by
  have DW : DgW inst r d x y t₀ t := ⟨W.adm, W.arr, W.win, W.ent, W.h8⟩
  induction s, h0 using Nat.le_induction with
  | base =>
    intro hs j hc
    exfalso
    rcases readyW_cols (W.arr t₀ le_rfl hs).1 j with h | h | h <;> rw [h] at hc <;>
      exact absurd hc (by decide)
  | succ s h0 ih =>
    intro hs l hc
    obtain ⟨hx, hy⟩ := al_pf_step inst r d W.adm
      (W.h8 (s + 1) (by omega) (by omega) ⟨l, by rw [hc]; decide⟩)
    obtain ⟨hcx, hrd⟩ := al_cx r x y hx hy
    rw [hcx, hrd]
    rcases al_rstep inst r d W.adm s l with ⟨hp, hcc, hph⟩ | ⟨-, hid, hp, hcc, hph⟩ |
      ⟨-, a, cf, hph, hp, hc1, hc2, σ, hσ, hcn, hpn⟩ | ⟨z, q, -, hph, hon, hcc, hph'⟩ |
      ⟨z, -, hph, hp, hcc, hph'⟩
    · rw [hp, hph]; exact ih (by omega) l (hcc ▸ hc)
    · have h := (ih (by omega) l (hcc ▸ hc)).2 (fun z hz => by rw [hid] at hz; cases hz)
      rw [hp, hph]
      exact ⟨fun z hz => (by cases hz), fun _ => h⟩
    · rw [hc1, hc2] at hcn hpn
      have hcn' : (bRule (flipX σ (r.posAt s l)) (colAt r s l) (flipO σ (gviewF cf l))).1 =
        cAlign2 := hcn.symm.trans hc
      have hal : colAt r s l = cAlign1 ∨ colAt r s l = cAlign1o := by
        rcases al_src _ _ _ (by rw [hcn']; decide) with h | h | h | h | h | h
        · exact absurd (hcn.symm.trans hc) (PhaseCertArrStepWinOff.sh_off_not_al2 _ _ _ (Or.inl h))
        · exact absurd (hcn.symm.trans hc) (PhaseCertArrStepWinOff.sh_off_not_al2 _ _ _ (Or.inr h))
        · exact h
        · exfalso; rw [h] at hcn'
          rcases al_mv1 (flipX σ (r.posAt s l)) (flipO σ (gviewF cf l)) with ⟨-, hb⟩ | hb <;>
            rw [hb] at hcn' <;> (dsimp only at hcn'; exact absurd hcn' (by decide))
        · exfalso; rw [h] at hcn'
          rcases al_mv2 (flipX σ (r.posAt s l)) (flipO σ (gviewF cf l)) with ⟨-, hb⟩ | hb <;>
            rw [hb] at hcn' <;> (dsimp only at hcn'; exact absurd hcn' (by decide))
        · exfalso; rw [h] at hcn'
          rcases al_mv3 (flipX σ (r.posAt s l)) (flipO σ (gviewF cf l)) with ⟨-, hb⟩ | hb <;>
            rw [hb] at hcn' <;> (dsimp only at hcn'; exact absurd hcn' (by decide))
      obtain ⟨m, h1, h2, hcf, -, -, hpx, hpy⟩ := dg_dsnap DW s h0 (by omega) l a cf hph
        (by rcases hal with h | h <;> rw [h] <;> decide)
      have hO : gviewF cf l = viewAt r m l := by rw [hcf]; rfl
      obtain ⟨hcm, hrm⟩ := al_cx r x y hpx hpy
      refine ⟨fun z hz => ?_, fun hn => absurd hpn (hn _)⟩
      rcases al_al1 (flipX σ (r.posAt s l)) _ hal (flipO σ (gviewF cf l)) with ⟨hT, hb⟩ | hb
      · have hz' : z = flipX σ (bRule (flipX σ (r.posAt s l)) (colAt r s l)
          (flipO σ (gviewF cf l))).2 := by rw [hpn] at hz; injection hz with h; exact h.symm
        rw [hz', hb, hO]
        rw [hO] at hT
        obtain ⟨-, hcxv, hrv⟩ := dg_view DW m h1 (by omega) l hσ hT
        have hR := dg_rad DW m h1 (by omega)
        show 2 * |flipX σ !₂[_, _] 0 - _| = _
        rw [flip_apply0, dg_v0, hcm, hrm]
        rcases dg_pivX2 (flipO σ (viewAt r m l)) (alignTgt (flipX σ (r.posAt s l)) (colAt r s l)
          (flipO σ (viewAt r m l))) with h | h <;> rw [h, hcxv, hrv, dg_half_eq hσ]
        · rw [abs_of_pos (by linarith)]; ring
        · rw [abs_neg, abs_of_pos (by linarith)]; ring
      · exfalso; rw [hb] at hcn'; dsimp only at hcn'
        rcases hal with h | h <;> rw [h] at hcn' <;> exact absurd hcn' (by decide)
    · have h := (ih (by omega) l (hcc ▸ hc)).1 z hph
      refine ⟨fun z' hz' => ?_, fun hn => absurd hph' (hn _)⟩
      rw [hph'] at hz'; injection hz' with e; rw [← e]; exact h
    · have h := (ih (by omega) l (hcc ▸ hc)).1 z hph
      refine ⟨fun z' hz' => (by rw [hph'] at hz'; cases hz'), fun _ => by rw [hp]; exact h⟩

open PhaseCertArrExp PhaseCertArrDodge PhaseCertArrStepWinOff in
/-- **Preservation of `LandLow`** by one step (the proof of `landBox_step`, with the exact landing
point `lp_al2`). -/
theorem lp_landLow_step {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ)
    (ht : t₀ ≤ t) (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hinv : ∀ s ≤ t + 1, Inv r s)
    (hent : Entrants r {x, y} (t + 1)) (hX : ExpNoDodge r x y (t + 1))
    (hA : ArrInv r x y t₀ (t + 1)) (hL : LandLow r x y t₀ t)
    (hAl2 : ∀ l, colAt r t l = cAlign2 → (∀ z : P, (r.state t).phase l ≠ .moving z) →
      2 * |r.posAt t l 0 - cxAt r x y t| = radAt r x y t) :
    LandLow r x y t₀ (t + 1) := by
  have W := wo_W (d := d) hadm hH hWin hent hX hA
  have hC := wo_ctx inst r d hadm x y t₀ t ht hH hWin hinv hent hA
  have hAux1 : Aux r x y t₀ (t + 1) := aux_step inst r d hadm x y t₀ t hC
  have hAux0 : Aux r x y t₀ t := hC.2.2.2.2 t ht le_rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hEND, -⟩ := hWin t ht le_rfl
  have hP0 : PivPart r x y t₀ t := dg_piv W t ht le_rfl
  have hP1 : PivPart r x y t₀ (t + 1) := hA.2.1
  have hD0 : DodgePart r x y t₀ t := (W.arr t ht le_rfl).2.2.2.2.1
  have hR0 := dg_rad W t ht le_rfl
  have hxy : x ≠ y := (W.arr t₀ le_rfl ht).1.1.1
  have hhist : ∀ l, (colAt r (t + 1) l = cOff ∨ colAt r (t + 1) l = cMid) →
      (∃ s, t₀ ≤ s ∧ s ≤ t + 1 ∧ ¬ (colAt r s l = cOff ∨ colAt r s l = cMid)) →
      ∃ s, t₀ ≤ s ∧ s ≤ t ∧ ¬ (colAt r s l = cOff ∨ colAt r s l = cMid) := by
    rintro l hl ⟨s, h1, h2, h3⟩
    rcases Nat.lt_or_ge s (t + 1) with hs | hs
    · exact ⟨s, h1, by omega, h3⟩
    · rw [show s = t + 1 by omega] at h3; exact absurd hl h3
  have hother : ∀ p, (p = x ∨ p = y) → ∃ q, (q = x ∧ p = y) ∨ (q = y ∧ p = x) := by
    rintro p (h | h)
    · exact ⟨y, Or.inr ⟨rfl, h⟩⟩
    · exact ⟨x, Or.inl ⟨rfl, h⟩⟩
  have hqne : ∀ p q, ((q = x ∧ p = y) ∨ (q = y ∧ p = x)) → q ≠ p := by
    intro p q hqp
    rcases hqp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact hxy
    · exact Ne.symm hxy
  have hpos2 : ∀ p q, ((q = x ∧ p = y) ∨ (q = y ∧ p = x)) →
      r.posAt (t + 1) p = r.posAt t p → r.posAt (t + 1) q = r.posAt t q →
      cxAt r x y (t + 1) = cxAt r x y t ∧ radAt r x y (t + 1) = radAt r x y t := by
    intro p q hqp hp hq
    rcases hqp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at hq; rw [h2] at hp; exact dg_cx r x y hq hp
    · rw [h1] at hq; rw [h2] at hp; exact dg_cx r x y hp hq
  have hqpiv : ∀ p q, ((q = x ∧ p = y) ∨ (q = y ∧ p = x)) → ∀ s, PivPart r x y t₀ s →
      colAt r s q ∈ pivFam := by
    intro p q hqp s hP
    rcases hqp with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
    · exact hP.1
    · exact hP.2.1
  have hqnot : ∀ p q, ((q = x ∧ p = y) ∨ (q = y ∧ p = x)) → ∀ s,
      ¬ (colAt r s x ∈ expFam ∨ colAt r s y ∈ expFam) → colAt r s q ∉ expFam := by
    intro p q hqp s hn hq
    rcases hqp with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] at hq
    · exact hn (Or.inl hq)
    · exact hn (Or.inr hq)
  have hsome : ∀ s, (colAt r s x ∈ expFam ∨ colAt r s y ∈ expFam) →
      ∃ p, (p = x ∨ p = y) ∧ colAt r s p ∈ expFam := by
    intro s h
    rcases h with h | h
    · exact ⟨x, Or.inl rfl, h⟩
    · exact ⟨y, Or.inr rfl, h⟩
  have hpnot : ∀ p, (p = x ∨ p = y) → ∀ s,
      ¬ (colAt r s x ∈ expFam ∨ colAt r s y ∈ expFam) → colAt r s p ∉ expFam := by
    intro p hp s hn h
    rcases hp with hp | hp <;> rw [hp] at h
    · exact hn (Or.inl h)
    · exact hn (Or.inr h)
  -- before the expansion and at its exit
  have hpre : ¬ (colAt r (t + 1) x ∈ expFam ∨ colAt r (t + 1) y ∈ expFam) →
      ∀ l, (colAt r (t + 1) l = cOff ∨ colAt r (t + 1) l = cMid) →
        (∃ s, t₀ ≤ s ∧ s ≤ t ∧ ¬ (colAt r s l = cOff ∨ colAt r s l = cMid)) →
        7 ≤ 2 * |r.posAt (t + 1) l 0 - cxAt r x y (t + 1)| := by
    intro hn1 l hl hh
    obtain ⟨hpos, hprev⟩ := wo_om_prev inst r d hadm t l hl
    by_cases hE0 : colAt r t x ∈ expFam ∨ colAt r t y ∈ expFam
    · obtain ⟨c, R, e, hW0⟩ := hAux0.2 hE0
      obtain ⟨p, hp, hpE⟩ := hsome t hE0
      have hpE1 := hpnot p hp (t + 1) hn1
      rcases wo_col inst r d hadm t p with hcc | ⟨a, cf, σ, hev, -, -, -, hcl, hpp, hcn, -⟩
      · exact absurd (by rw [hcc]; exact hpE) hpE1
      have hpEd : colAt r t p = cExpanded := by
        have hout : (bRule (flipX σ (cf p).1) (cf p).2 (flipO σ (gviewF cf p))).1 ∉ expFam := by
          rw [← hcn]; exact hpE1
        have h := exp_exit _ _ _ (by rw [hcl]; exact hpE) hout
        rw [hcl] at h; exact h
      obtain ⟨q, hqp⟩ := hother p hp
      obtain ⟨hqpos, hqcol, -⟩ := unch_of inst r d hadm t (Or.inr (Or.inl hev)) q (hqne p q hqp)
      have hqpf : colAt r t q = cPivot ∨ colAt r t q = cPrefree ∨ colAt r t q = cFree := by
        rw [← hqcol]
        exact dg_piv_cases _ (hqpiv p q hqp (t + 1) hP1) (hqnot p q hqp (t + 1) hn1)
      obtain ⟨hcx, hrad⟩ := wo_geom hW0.1 q p hqp hqpf
      have hrR : radAt r x y t = 2 * R := by
        rcases hrad with ⟨-, h⟩ | ⟨h, -⟩
        · rw [hpEd] at h; exact absurd h (by decide)
        · exact h
      have hst := hpos2 p q hqp hpp hqpos
      have hl0 : colAt r t l = cOff ∨ colAt r t l = cMid := by
        rcases hprev with h | ⟨h, -⟩
        · exact h
        · exact absurd (show colAt r t l ∈ dodgeFam by rw [h]; decide) (hEND hE0 l).1
      have hO := hL.2 hE0 c R e ⟨hW0.1.1, hW0.1.2.1, hW0.1.2.2.1⟩ l hl0 hh
      rw [hpos, hst.1, hcx]
      exact hO
    · have hpf := dg_pf_of hP0 hE0
      have hxs := stay_pos inst r d hadm t x (by rcases hpf.1 with e | e | e <;> rw [e] <;> decide)
      have hys := stay_pos inst r d hadm t y (by rcases hpf.2 with e | e | e <;> rw [e] <;> decide)
      obtain ⟨hcx, hrd⟩ := dg_cx r x y hxs hys
      rw [hpos, hcx]
      rcases hprev with hl0 | ⟨hal, hnm⟩
      · exact hL.1 hE0 l hl0 hh
      · linarith [hAl2 l hal hnm]
  -- during the expansion: the anchor of `Aux`
  have hkey : (colAt r (t + 1) x ∈ expFam ∨ colAt r (t + 1) y ∈ expFam) →
      ∃ c R e, AuxW r x y t₀ (t + 1) c R e ∧
        ∀ l, (colAt r (t + 1) l = cOff ∨ colAt r (t + 1) l = cMid) →
          (∃ s, t₀ ≤ s ∧ s ≤ t ∧ ¬ (colAt r s l = cOff ∨ colAt r s l = cMid)) →
          7 ≤ 2 * |r.posAt (t + 1) l 0 - c| := by
    intro hE1
    by_cases hE0 : colAt r t x ∈ expFam ∨ colAt r t y ∈ expFam
    · obtain ⟨c, R, e, hW0⟩ := hAux0.2 hE0
      refine ⟨c, R, e, exp_keep inst r d hadm x y t₀ t c R e ⟨hC, hW0, hE0, hE1⟩,
        fun l hl hh => ?_⟩
      obtain ⟨hpos, hprev⟩ := wo_om_prev inst r d hadm t l hl
      have hl0 : colAt r t l = cOff ∨ colAt r t l = cMid := by
        rcases hprev with h | ⟨h, -⟩
        · exact h
        · exact absurd (show colAt r t l ∈ dodgeFam by rw [h]; decide) (hEND hE0 l).1
      rw [hpos]
      exact hL.2 hE0 c R e ⟨hW0.1.1, hW0.1.2.1, hW0.1.2.2.1⟩ l hl0 hh
    · obtain ⟨c, R, e, hW1⟩ := hAux1.2 hE1
      obtain ⟨p, hp, hpE⟩ := hsome (t + 1) hE1
      have hpE0 := hpnot p hp t hE0
      rcases wo_col inst r d hadm t p with hcc | ⟨a, cf, σ, hev, -, -, -, hcl, hpp, hcn, -⟩
      · exact absurd (by rw [← hcc]; exact hpE) hpE0
      obtain ⟨q, hqp⟩ := hother p hp
      obtain ⟨hqpos, hqcol, -⟩ := unch_of inst r d hadm t (Or.inr (Or.inl hev)) q (hqne p q hqp)
      have hqpf : colAt r (t + 1) q = cPivot ∨ colAt r (t + 1) q = cPrefree ∨ colAt r (t + 1) q = cFree := by
        rw [hqcol]
        exact dg_piv_cases _ (hqpiv p q hqp t hP0) (hqnot p q hqp t hE0)
      obtain ⟨hcx, hrad⟩ := wo_geom hW1.1 q p hqp hqpf
      have hrR : radAt r x y (t + 1) = R := by
        rcases hrad with ⟨h, -⟩ | ⟨-, h⟩
        · exact h
        · exfalso
          rw [h] at hcn
          rcases ra_expanded_src _ _ _ hcn.symm with e' | e' <;> rw [hcl] at e' <;>
            exact hpE0 (by rw [e']; decide)
      have hst := hpos2 p q hqp hpp hqpos
      refine ⟨c, R, e, hW1, fun l hl hh => ?_⟩
      have hlp : l ≠ p := by
        intro h; rw [h] at hl
        rcases hl with e' | e' <;> rw [e'] at hpE <;> exact absurd hpE (by decide)
      obtain ⟨hlpos, hlcol, -⟩ := unch_of inst r d hadm t (Or.inr (Or.inl hev)) l hlp
      have hl0 : colAt r t l = cOff ∨ colAt r t l = cMid := by rw [← hlcol]; exact hl
      rw [hlpos, ← hcx, hst.1]
      exact hL.1 hE0 l hl0 hh
  refine ⟨fun hn l hl hh => hpre hn l hl (hhist l hl hh), fun hE1 c' R' e' hanc l hl hh => ?_⟩
  obtain ⟨c, R, e, hW1, hk⟩ := hkey hE1
  obtain ⟨rfl, rfl, -⟩ :=
    wo_anchor_unique ⟨hW1.1.1, hW1.1.2.1, hW1.1.2.2.1⟩ hanc hP1.1 hP1.2.1
  exact hk l hl (hhist l hl hh)

open PhaseCertArrLook in
/-- **`LandLow` on the window.** -/
theorem lp_landLow {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t)
    (hinv : ∀ s ≤ t, Inv r s) (s : ℕ) (h0 : t₀ ≤ s) : s ≤ t → LandLow r x y t₀ s := by
  induction s, h0 using Nat.le_induction with
  | base =>
    intro _
    have h : ∀ l, (colAt r t₀ l = cOff ∨ colAt r t₀ l = cMid) →
        ¬ ∃ s, t₀ ≤ s ∧ s ≤ t₀ ∧ ¬ (colAt r s l = cOff ∨ colAt r s l = cMid) := by
      rintro l hl ⟨s, h1, h2, h3⟩
      obtain rfl : s = t₀ := by omega
      exact h3 hl
    exact ⟨fun _ l hl hh => absurd hh (h l hl), fun _ _ _ _ _ l hl hh => absurd hh (h l hl)⟩
  | succ s h0 ih =>
    intro hs
    exact lp_landLow_step inst r d W.adm x y t₀ s h0 (fun u a b => W.arr u a (by omega))
      (fun u a b => W.win u a (by omega)) (fun u a => hinv u (by omega))
      (fun u a => W.ent u (by omega)) (W.win (s + 1) (by omega) hs).2.2.2.2.2.2.2.2.2.2.2.1
      (W.arr (s + 1) (by omega) hs).2 (ih (by omega))
      (fun l hc hn => (lp_al2 W s h0 (by omega) l hc).2 hn)

open PhaseCertArrLook in
/-- No pivot expands at a fresh selecting *Look*. -/
theorem lp_nexp {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (m : ℕ)
    (h0 : t₀ ≤ m) (hm : m ≤ t) (j : Fin k) (hom : colAt r m j = cOff ∨ colAt r m j = cMid) (σ : ℝ)
    (hout : (gRule σ (r.posAt m j) (colAt r m j) (viewAt r m j)).1 ∈
      ({cAlign1, cMv1, cAlign1o} : Finset Col)) :
    ¬ (colAt r m x ∈ expFam ∨ colAt r m y ∈ expFam) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨⟨-, -, hENF, -⟩, -⟩, -⟩ := W.win m h0 hm
  intro hexp
  have hE : ∀ l, colAt r m l ∈ pivFam → l = x ∨ l = y := by
    intro l hl
    by_contra hne
    push Not at hne
    exact W.ent m (by omega) l (by simp [hne.1, hne.2]) (Finset.mem_union_right _ hl)
  exact PhaseCertArrStepExpND.nd_fresh r m x y hE hexp (hENF hexp) j hom σ hout

open PhaseCertArrLook in
/-- **A dodger's selection point**: it has stood there since `t₀`, or it is at least `7 / 2` from
the centre line. -/
theorem lp_never {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t)
    (hinv : ∀ s ≤ t, Inv r s) (m : ℕ)
    (h0 : t₀ ≤ m) (hm : m ≤ t) (j : Fin k) (hom : colAt r m j = cOff ∨ colAt r m j = cMid) (σ : ℝ)
    (hout : (gRule σ (r.posAt m j) (colAt r m j) (viewAt r m j)).1 ∈
      ({cAlign1, cMv1, cAlign1o} : Finset Col)) :
    7 ≤ 2 * |r.posAt m j 0 - cxAt r x y m| ∨ ∀ w, t₀ ≤ w → w ≤ m → r.posAt w j = r.posAt m j := by
  by_cases hoff : ∀ w, t₀ ≤ w → w ≤ m → colAt r w j = cOff ∨ colAt r w j = cMid
  · right
    intro w h1 h2
    have hOS : ∀ w, t₀ ≤ w → w ≤ m → r.posAt w j = r.posAt t₀ j := fun w h1 h2 =>
      (W.win w h1 (by omega)).2.2.2.2.2.2.2.2.1 j (fun v hv1 hv2 => hoff v hv1 (hv2.trans h2))
    rw [hOS w h1 h2, hOS m h0 le_rfl]
  · left
    push Not at hoff
    obtain ⟨w, a, b, c1, c2⟩ := hoff
    exact (lp_landLow W hinv m h0 hm).1 (lp_nexp W m h0 hm j hom σ hout) j hom
      ⟨w, a, b, fun h => h.elim c1 c2⟩

/-- A point of a circle of radius `R ≥ 7` more than `1` below its top is at least `3` aside. -/
theorem lp_circ {e w h R : ℝ} (he : e = 1 ∨ e = -1) (hR : 7 ≤ R) (hd : R ^ 2 = w ^ 2 + h ^ 2)
    (h0 : 0 ≤ h) (h1 : h ≤ R - 1) (hw : 0 < e * w) : 3 ≤ e * w := by
  have hsq : (e * w) ^ 2 = w ^ 2 := by
    rw [mul_pow]; rcases he with rfl | rfl <;> norm_num
  by_contra hlt
  push Not at hlt
  nlinarith

open PhaseCertArrLook PhaseCertArrDodge PhaseCertPostLookMv in
/-- **Targets of `move2`, `move3`, `move4`**: the robot's point, or at least `3` out on its side. -/
theorem lp_tgt3 {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (s : ℕ)
    (h0 : t₀ ≤ s) (hs : s ≤ t) (l : Fin k)
    (hc : colAt r s l = cMv2 ∨ colAt r s l = cMv3 ∨ colAt r s l = cMv4) (e : ℝ)
    (he : e = 1 ∨ e = -1) (hpe : 0 < e * (r.posAt s l 0 - cxAt r x y s)) :
    tgt r s l = r.posAt s l ∨ 3 ≤ e * (tgt r s l 0 - cxAt r x y s) := by
  have DW : DgW inst r d x y t₀ t := ⟨W.adm, W.arr, W.win, W.ent, W.h8⟩
  have hR := al_rad W s h0 hs
  have hmvc : colAt r s l ∈ mvFam := by rcases hc with h | h | h <;> rw [h] <;> decide
  obtain ⟨-, -, -, -, hD, -⟩ := W.arr s h0 hs
  rcases al_tgt W.adm s l with h | ⟨z, hz, h⟩ | ⟨a, cf, σ, hph, hσ, -, -, h⟩
  · exact Or.inl h
  · right
    rw [h]
    rcases hc with hc | hc | hc
    · obtain ⟨e', he', hpe', hm, -⟩ := hD.2.2.2.2.1 l hc
      have := pm_sgn_eq he he' hpe hpe'
      rw [hm z hz, dg_v0, this]; rcases he with rfl | rfl <;> linarith
    · obtain ⟨T, hT, hm, -⟩ := pm_h3 DW s h0 hs l e he hc hpe
      have hTl := pm_top_le DW s h0 hs l e he hmvc hpe T hT
      have h3 := (hm z hz).1
      have := pm_sqrt hR (τ := max T (lpY r x t₀ + 1) - lpY r x t₀)
        (by linarith [le_max_right T (lpY r x t₀ + 1)])
        (sub_le_iff_le_add.2 (max_le (by linarith) (by linarith)))
      linarith
    · obtain ⟨-, -, -, -, -, -, -, hVL, -, -, -, -, ⟨-, -, hMS, -, -⟩, -⟩ := W.win s h0 hs
      obtain ⟨e', he', hpe', hm⟩ := hMS l (by rw [hc]; decide)
      have hee := pm_sgn_eq he he' hpe hpe'
      have hz0 := hm z hz
      rw [hee] at hz0
      obtain ⟨hz1, hz2⟩ := (hD.2.2.2.2.2.2.1 l hc).2.2.1 z hz
      have hz3 := (hVL l (by rw [hc]; decide)).2 z hz
      have hd := pc_dist_sq z !₂[cxAt r x y s, lpY r x t₀]
      rw [hz2, dg_v0, dg_v1] at hd
      exact lp_circ he hR hd (by linarith) (by linarith) hz0
  · obtain ⟨m, h1, h2, hid, hcf, hall⟩ := pm_snap DW s h0 hs l a cf hph
      (by rcases hc with h | h | h <;> rw [h] <;> decide)
    obtain ⟨hcm, hpm, hcxm, hrm⟩ := hall m le_rfl h2.le
    have hO : gviewF cf l = viewAt r m l := by rw [hcf]; rfl
    rw [hO] at h
    have hmm : colAt r m l ∈ mvFam := by rw [hcm]; exact hmvc
    have hpem : 0 < e * (r.posAt m l 0 - cxAt r x y m) := by rw [hpm, hcxm]; exact hpe
    have hRm := al_rad W m h1 (by omega)
    rw [h, ← hpm, ← hcxm]
    have fin : ∀ c : Col, colAt r m l = c → colAt r s l = c := fun c h => by rw [← hcm]; exact h
    rcases hc with hc | hc | hc
    · have hcm2 : colAt r m l = cMv2 := by rw [hcm]; exact hc
      have h2' := pm_h2 DW m h1 (by omega) l hcm2 hid e he hpem
      obtain ⟨T, hT⟩ := pm_top_exists DW m h1 (by omega) e
      have hTl := pm_top_le DW m h1 (by omega) l e he hmm hpem T hT
      have hv := fun hTP => pm_view DW m h1 (by omega) l e he hmm hpem T hT (Or.inl h2') σ hσ hTP
      rw [hc]
      rcases pm_rule2 hσ he hpem hv with ⟨-, h3⟩ | ⟨h3, -⟩
      · exact Or.inl h3
      · right
        rw [h3]
        have := pm_sqrt hRm (τ := max T (lpY r x t₀ + 1) - lpY r x t₀)
          (by linarith [le_max_right T (lpY r x t₀ + 1)])
          (sub_le_iff_le_add.2 (max_le (by linarith) (by linarith)))
        linarith
    · have hcm2 : colAt r m l = cMv3 := by rw [hcm]; exact hc
      obtain ⟨T, hT, -, hidz⟩ := pm_h3 DW m h1 (by omega) l e he hcm2 hpem
      have h3' := hidz (fun z hz => by rw [hid] at hz; cases hz)
      have hTl := pm_top_le DW m h1 (by omega) l e he hmm hpem T hT
      have hv := fun hTP => pm_view DW m h1 (by omega) l e he hmm hpem T hT (Or.inr h3') σ hσ hTP
      rw [hc]
      rcases pm_rule3 hσ he hpem hv with h3 | ⟨h3, -⟩
      · exact Or.inl h3
      · right
        rw [h3]
        have := (pm_sqrt4 hRm (by linarith [hT.1])
          (by linarith : T - lpY r x t₀ ≤ radAt r x y m - 4)).1
        rw [show T + 3 - lpY r x t₀ = T - lpY r x t₀ + 3 by ring]; linarith
    · left
      rw [hc, pm_mv4]; exact Bridge.fb_flip_flip hσ _

open PhaseCertArrLook PhaseCertArrDodge PhaseCertPostLookMv PrefreeGeo in
/-- **`move3` and `move4` robots are at least `3` out** (window induction). -/
theorem lp_out3 {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (s : ℕ)
    (h0 : t₀ ≤ s) : s ≤ t → ∀ l, (colAt r s l = cMv3 ∨ colAt r s l = cMv4) →
      ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ 3 ≤ e * (r.posAt s l 0 - cxAt r x y s) := by
  have DW : DgW inst r d x y t₀ t := ⟨W.adm, W.arr, W.win, W.ent, W.h8⟩
  induction s, h0 using Nat.le_induction with
  | base =>
    intro hs j hc
    exfalso
    rcases readyW_cols (W.arr t₀ le_rfl hs).1 j with h | h | h <;> rw [h] at hc <;>
      exact absurd hc (by decide)
  | succ s h0 ih =>
    intro hs l hc
    have hdf : colAt r (s + 1) l ∈ dodgeFam := by rcases hc with h | h <;> rw [h] <;> decide
    obtain ⟨hx, hy⟩ := al_pf_step inst r d W.adm (W.h8 (s + 1) (by omega) (by omega) ⟨l, hdf⟩)
    obtain ⟨hcx, -⟩ := al_cx r x y hx hy
    rw [hcx]
    rcases dg_step DW s h0 (by omega) l hdf with
      ⟨hcc, hp, -⟩ | ⟨hcc, z, hz, hon, -⟩ | ⟨hnm, hp, -⟩
    · rw [hp]; exact ih (by omega) l (by rw [← hcc]; exact hc)
    · obtain ⟨e, he, h3⟩ := ih (by omega) l (by rw [← hcc]; exact hc)
      refine ⟨e, he, ?_⟩
      have htz : tgt r s l = z := by unfold tgt; rw [hz]
      rcases lp_tgt3 W s h0 (by omega) l (by right; rw [← hcc]; exact hc) e he (by linarith) with
        h | h
      · rw [htz] at h; rw [h, segment_same] at hon; rw [Set.mem_singleton_iff.1 hon]; exact h3
      · rw [htz] at h; exact fl_seg h3 h hon
    · rw [hp]
      rcases PhaseCertArrStepExpND.nd_col_out inst r d W.adm s l with h | ⟨p, O, h⟩
      · exact ih (by omega) l (by rw [← h]; exact hc)
      · have hsrc := al_src p _ O (by rw [← h]; exact hdf)
        rw [h] at hc
        rcases hsrc with g | g | g | g | g | g
        · exfalso
          obtain ⟨-, -, -, hs⟩ := al_off p _ O (Or.inl g) (by rw [← h]; exact hdf)
          rcases hs with ⟨-, hb⟩ | ⟨-, -, hb | hb⟩ <;> rw [hb] at hc <;>
            (dsimp only at hc; exact absurd hc (by decide))
        · exfalso
          obtain ⟨-, -, -, hs⟩ := al_off p _ O (Or.inr g) (by rw [← h]; exact hdf)
          rcases hs with ⟨-, hb⟩ | ⟨-, -, hb | hb⟩ <;> rw [hb] at hc <;>
            (dsimp only at hc; exact absurd hc (by decide))
        · exfalso
          rcases al_al1 p _ g O with ⟨-, hb⟩ | hb <;> rw [hb] at hc <;> dsimp only at hc
          · exact absurd hc (by decide)
          · rcases g with g | g <;> rw [g] at hc <;> exact absurd hc (by decide)
        · exfalso; rw [g] at hc
          rcases al_mv1 p O with ⟨-, hb⟩ | hb <;> rw [hb] at hc <;>
            (dsimp only at hc; exact absurd hc (by decide))
        · obtain ⟨e, he, -, -, hid⟩ := (W.arr s h0 (by omega)).2.2.2.2.1.2.2.2.2.1 l g
          refine ⟨e, he, ?_⟩
          rw [hid hnm, dg_v0]; rcases he with rfl | rfl <;> linarith
        · exact ih (by omega) l (Or.inl g)

/-- Separation from a linear functional (Cauchy–Schwarz). -/
theorem lp_sepn {z q : P} {a b D : ℝ} (hD : 0 < D)
    (h : D ≤ a * (q 0 - z 0) + b * (q 1 - z 1)) (h4 : 4 * (a ^ 2 + b ^ 2) < D ^ 2) :
    2 < dist z q := by
  apply (SegSeg.sq_two_lt dist_nonneg).2
  rw [pc_dist_sq]
  by_contra hn
  push Not at hn
  have hcs : (a * (q 0 - z 0) + b * (q 1 - z 1)) ^ 2 ≤
      (a ^ 2 + b ^ 2) * ((z 0 - q 0) ^ 2 + (z 1 - q 1) ^ 2) := by
    nlinarith [sq_nonneg (a * (q 1 - z 1) - b * (q 0 - z 0))]
  have h1 : D ^ 2 ≤ (a * (q 0 - z 0) + b * (q 1 - z 1)) ^ 2 := by
    apply pow_le_pow_left₀ hD.le h
  nlinarith [sq_nonneg a, sq_nonneg b, mul_le_mul_of_nonneg_left hn
    (add_nonneg (sq_nonneg a) (sq_nonneg b))]

open PhaseCertArrDodge in
/-- **The way to `h2` clears the pivot of its side**, from both boxes of the `move1` region. -/
theorem lp_wide {c Y e R A V : ℝ} (he : e = 1 ∨ e = -1) (hR : 7 ≤ R) (hAV : DgAW R A V) {p z q : P}
    (hp0 : e * (p 0 - c) < V) (hp1 : p 1 + A < Y)
    (hz : z ∈ segment ℝ p !₂[c + 3 * e, Y + 1]) (hq0 : e * (q 0 - c) = R) (hq1 : q 1 = Y) :
    2 < dist z q := by
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have key : ∀ a b K D : ℝ, 0 ≤ a → 0 ≤ b → a * V + b * (-A) ≤ K → a * 3 + b * 1 ≤ K →
      D = a * R - K → 0 < D → 4 * (a ^ 2 + b ^ 2) < D ^ 2 → 2 < dist z q := by
    intro a b K D ha hb h1 h2 hD hD0 h4
    have hzK : (a * e) * (z 0 - c) + b * (z 1 - Y) ≤ K := by
      obtain ⟨τ, τ0, τ1, hτ⟩ := PhaseCertArrExp.seg_coord hz
      have e0 : (a * e) * (z 0 - c) + b * (z 1 - Y) =
          (1 - τ) * (a * (e * (p 0 - c)) + b * (p 1 - Y)) + τ * (a * 3 + b * 1) := by
        rw [hτ 0, hτ 1, dg_v0, dg_v1]
        linear_combination (3 * τ * a) * hee
      have h3 : a * (e * (p 0 - c)) + b * (p 1 - Y) ≤ K := by
        have := mul_le_mul_of_nonneg_left hp0.le ha
        have := mul_le_mul_of_nonneg_left (show p 1 - Y ≤ -A by linarith) hb
        linarith
      rw [e0]
      nlinarith
    refine lp_sepn (a := a * e) (b := b) hD0 ?_ ?_
    · rw [hq1]
      have : a * e * (q 0 - z 0) = a * R - (a * e) * (z 0 - c) := by rw [← hq0]; ring
      rw [this, hD]; linarith
    · have : (a * e) ^ 2 = a ^ 2 := by rw [mul_pow, show e ^ 2 = e * e by ring, hee, mul_one]
      rw [this]; exact h4
  rcases hAV with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine key 6 (R - 7 / 4) (R + 65 / 4) (5 * R - 65 / 4) (by norm_num) (by linarith) (by linarith)
      (by linarith) (by ring) (by linarith) ?_
    nlinarith
  · refine key 3 (5 * R / 8 - 7 / 4) (5 * R / 8 + 29 / 4) (19 * R / 8 - 29 / 4) (by norm_num)
      (by linarith) (by linarith) (by linarith) (by ring) (by linarith) ?_
    nlinarith

open PhaseCertArrLook PhaseCertArrDodge in
/-- The region of `move1` robots on the window. -/
theorem lp_reg {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (s : ℕ)
    (h0 : t₀ ≤ s) : s ≤ t → DgMv r x y t₀ s := by
  have DW : DgW inst r d x y t₀ t := ⟨W.adm, W.arr, W.win, W.ent, W.h8⟩
  induction s, h0 using Nat.le_induction with
  | base =>
    intro hs l hc
    exfalso
    rcases readyW_cols (W.arr t₀ le_rfl hs).1 l with h | h | h <;> rw [h] at hc <;>
      exact absurd hc (by decide)
  | succ s h0 ih => exact fun hs => dg_mv_step DW s h0 (by omega) (ih (by omega))

open PhaseCertArrLook PhaseCertArrDodge in
/-- A pivot showing `pivot`/`free` targets its own point. -/
theorem lp_pivrest {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (s : ℕ)
    (l : Fin k) (hcl : colAt r s l = cPivot ∨ colAt r s l = cPrefree ∨ colAt r s l = cFree) :
    tgt r s l = r.posAt s l := by
  cases hph : (r.state s).phase l with
  | idle => simp [tgt, hph]
  | moving z =>
    have h1 : tgt r s l = z := by unfold tgt; rw [hph]
    rw [h1]
    exact dg_fix_pending inst r d W.adm s l z
      (by rcases hcl with h | h | h <;> rw [h] <;> decide) hph
  | looked a cf =>
    exact PhaseCertLookS1Exp.ex_tgt_looked inst r d W.adm s l a cf hph
      (hcl.elim Or.inl fun h => Or.inr (Or.inl h))

/-- **A `DodgeSel` *Look*** of `j` at `m < t` with centre and radius as at `t`: since `m` the robot
has not been below its selection height, and at that height it stands at its selection point. -/
structure DSel {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (t₀ : ℕ) (j : Fin k) (m t : ℕ) (σ : ℝ) : Prop where
  h0 : t₀ ≤ m
  hlt : m < t
  look : r.ev m = .look j
  om : colAt r m j = cOff ∨ colAt r m j = cMid
  hσ : σ = 1 ∨ σ = -1
  two : TwoPiv (flipO σ (viewAt r m j))
  sec : flipX σ (r.posAt m j) 1 = secY (flipO σ (viewAt r m j))
  dsel : DodgeSel (flipX σ (r.posAt m j)) (flipO σ (viewAt r m j))
  out : (gRule σ (r.posAt m j) (colAt r m j) (viewAt r m j)).1 = cMv1
  hcx : cxAt r x y m = cxAt r x y t
  up : ∀ w, m ≤ w → w ≤ t → r.posAt m j 1 ≤ r.posAt w j 1 ∧
    (r.posAt w j 1 ≤ r.posAt m j 1 → r.posAt w j = r.posAt m j)

open PhaseCertArrLook in
/-- A dodger's selection point is off the centre line. -/
theorem DSel.ne {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) {j : Fin k}
    {m : ℕ} {σ : ℝ} (D : DSel r x y t₀ j m t σ) : r.posAt m j 0 ≠ cxAt r x y t := by
  obtain ⟨-, hcxv, -⟩ := al_view W m D.h0 D.hlt.le j D.hσ D.two
  intro h
  apply D.dsel.1
  rw [hcxv, flip_apply0, h, D.hcx, sub_self]
  unfold sgn; simp

open PhaseCertArrLook PrefreeGeo in
/-- **Two dodgers on opposite sides**: their selection points are at least `2` apart in `x`, or one
of them had landed (`LandLow`: at least `7 / 2` out), or `l` was already above `L_p - 2` when `j`
selected and both started more than `8` below `L_p`. -/
theorem lp_dd {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t)
    (hinv : ∀ s ≤ t, Inv r s) (j l : Fin k) (hjl : j ≠ l)
    (hjx : j ≠ x) (hjy : j ≠ y) (hlx : l ≠ x) (hly : l ≠ y) (mj ml : ℕ) (σj σl : ℝ)
    (Dj : DSel r x y t₀ j mj t σj) (Dl : DSel r x y t₀ l ml t σl)
    (hlow : ∀ w, mj ≤ w → w ≤ t → r.posAt w j 1 ≤ lpY r x t₀ - 2) (e : ℝ) (he : e = 1 ∨ e = -1)
    (ha : 0 < e * (r.posAt mj j 0 - cxAt r x y t))
    (hb : 0 < -e * (r.posAt ml l 0 - cxAt r x y t)) :
    2 ≤ e * (r.posAt mj j 0 - cxAt r x y t) + -e * (r.posAt ml l 0 - cxAt r x y t) ∨
    7 / 2 ≤ e * (r.posAt mj j 0 - cxAt r x y t) ∨ 7 / 2 ≤ -e * (r.posAt ml l 0 - cxAt r x y t) ∨
    (ml < mj ∧ lpY r x t₀ - 2 < r.posAt mj l 1 ∧ r.posAt mj j 1 + 8 < lpY r x t₀ ∧
      r.posAt ml l 1 + 8 < lpY r x t₀) := by
  have hne' : -e = 1 ∨ -e = -1 := by rcases he with rfl | rfl <;> norm_num
  have hlj := Dj.hlt
  have hll := Dl.hlt
  have hj0 := Dj.h0
  have hl0 := Dl.h0
  rcases lp_never W hinv mj hj0 hlj.le j Dj.om σj (by rw [Dj.out]; decide) with h | hnj
  · right; left; rw [Dj.hcx, al_abs he ha] at h; linarith
  rcases lp_never W hinv ml hl0 hll.le l Dl.om σl (by rw [Dl.out]; decide) with h | hnl
  · right; right; left; rw [Dl.hcx, al_abs hne' hb] at h; linarith
  have hready := (W.arr t₀ le_rfl (by omega)).1.1.2.2.2.2
  have hgj : r.posAt mj j 1 + 8 < lpY r x t₀ := by
    have := (hready j hjx hjy).2; rw [hnj t₀ le_rfl hj0] at this; exact this
  have hgl : r.posAt ml l 1 + 8 < lpY r x t₀ := by
    have := (hready l hlx hly).2; rw [hnl t₀ le_rfl hl0] at this; exact this
  have hne : mj ≠ ml := by
    intro h; have h1 := Dj.look; rw [h, Dl.look] at h1; injection h1 with h1; exact hjl h1.symm
  -- both at their points on one line at a time `w ≤ t`
  have fin : ∀ w ≤ t, r.posAt w j = r.posAt mj j → r.posAt w l = r.posAt ml l →
      r.posAt mj j 1 = r.posAt ml l 1 →
      2 ≤ e * (r.posAt mj j 0 - cxAt r x y t) + -e * (r.posAt ml l 0 - cxAt r x y t) := by
    intro w hw h1 h2 h3
    have hs := W.sep w hw j l hjl
    rw [h1, h2, c1u_hd h3] at hs
    rcases he with rfl | rfl
    · rw [abs_of_pos (by linarith)] at hs; linarith
    · rw [abs_of_neg (by linarith)] at hs; linarith
  have lowl : r.posAt ml j 1 ≤ r.posAt ml l 1 ∨ lpY r x t₀ - 2 < r.posAt ml j 1 :=
    al_low W ml hl0 hll.le l Dl.hσ Dl.two Dl.sec j
  have lowj : r.posAt mj l 1 ≤ r.posAt mj j 1 ∨ lpY r x t₀ - 2 < r.posAt mj l 1 :=
    al_low W mj hj0 hlj.le j Dj.hσ Dj.two Dj.sec l
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    have e1 := hnl mj hj0 hlt.le
    have h1 : r.posAt ml l 1 ≤ r.posAt mj j 1 := by
      rw [e1] at lowj; rcases lowj with h | h <;> linarith
    have h2 : r.posAt ml j 1 ≤ r.posAt ml l 1 := by
      rcases lowl with h | h
      · exact h
      · linarith [hlow ml hlt.le hll.le]
    obtain ⟨u1, u2⟩ := Dj.up ml hlt.le hll.le
    exact fin ml hll.le (u2 (by linarith)) rfl (by linarith)
  · by_cases hh : lpY r x t₀ - 2 < r.posAt mj l 1
    · right; right; right; exact ⟨hgt, hh, hgj, hgl⟩
    left
    have e1 := hnj ml hl0 hgt.le
    have h1 : r.posAt mj l 1 ≤ r.posAt mj j 1 := by
      rcases lowj with h | h
      · exact h
      · exact absurd h hh
    have h2 : r.posAt mj j 1 ≤ r.posAt ml l 1 := by
      rw [e1] at lowl; rcases lowl with h | h <;> linarith
    obtain ⟨u1, u2⟩ := Dl.up mj hgt.le hlj.le
    exact fin mj hlj.le rfl (u2 (by linarith)) (by linarith)

/-- An outward landing point is at least as far out. -/
theorem lp_outw2 {xj Z0 c e : ℝ} (he : e = 1 ∨ e = -1) (hj : 0 < e * (xj - c))
    (hout : 0 ≤ (xj - c) * (Z0 - xj)) : e * (xj - c) ≤ e * (Z0 - c) := by
  have hns : -e = 1 ∨ -e = -1 := by rcases he with rfl | rfl <;> norm_num
  rcases he with rfl | rfl
  · by_contra h; push Not at h
    nlinarith [mul_pos (show 0 < xj - c by linarith) (show 0 < xj - Z0 by linarith)]
  · by_contra h; push Not at h
    nlinarith [mul_pos (show 0 < c - xj by linarith) (show 0 < Z0 - xj by linarith)]

open PhaseCertArrLook PhaseCertArrDodge PrefreeGeo in
/-- **A dodge selection leans outward** (global coordinates), and its view satisfies `DodgeSel`. -/
theorem lp_dlean {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (m : ℕ)
    (h0 : t₀ ≤ m) (hm : m ≤ t) (l : Fin k) (hom : colAt r m l = cOff ∨ colAt r m l = cMid) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hout : (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).1 = cMv1) :
    TwoPiv (flipO σ (viewAt r m l)) ∧
    flipX σ (r.posAt m l) 1 = secY (flipO σ (viewAt r m l)) ∧
    DodgeSel (flipX σ (r.posAt m l)) (flipO σ (viewAt r m l)) ∧
    ∀ e : ℝ, (e = 1 ∨ e = -1) → 0 < e * (r.posAt m l 0 - cxAt r x y m) →
      e * (r.posAt m l 0 - cxAt r x y m) ≤
        e * ((gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).2 0 - cxAt r x y m) := by
  have hb : (bRule (flipX σ (r.posAt m l)) (colAt r m l) (flipO σ (viewAt r m l))).1 = cMv1 := hout
  obtain ⟨hT, -, hsec, hr⟩ := al_off _ _ _ hom (by rw [hb]; decide)
  rcases hr with ⟨hD, hrule⟩ | ⟨-, -, h | h⟩
  · refine ⟨hT, hsec, hD, fun e he hpos => ?_⟩
    obtain ⟨-, hcxv, -⟩ := al_view W m h0 hm l hσ hT
    have hss := sq_sigma hσ
    have e0 : (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).2 =
      flipX σ (bRule (flipX σ (r.posAt m l)) (colAt r m l) (flipO σ (viewAt r m l))).2 := rfl
    have hfx : flipX σ (r.posAt m l) 0 = σ * r.posAt m l 0 := flip_apply0 σ _
    have hcx' : cx (flipO σ (viewAt r m l)) = σ * cxAt r x y m := hcxv
    rw [e0, hrule, hfx, hcx', al_sgn hσ he hpos, flip_apply0]
    obtain ⟨u1, -⟩ := UpAngleFeas.upDest'_shift (flipX σ (r.posAt m l))
      (flipO σ (viewAt r m l)) (al_pm hσ he)
    rw [hfx] at u1
    set D := upDest' (flipX σ (r.posAt m l)) (flipO σ (viewAt r m l)) (σ * e) 3 0
    have e1 : e * (σ * D - cxAt r x y m) - e * (r.posAt m l 0 - cxAt r x y m) =
        σ * e * (D - σ * r.posAt m l 0) := by linear_combination (-e * r.posAt m l 0) * -hss
    linarith
  · exfalso; rw [h] at hb; dsimp only at hb; exact absurd hb (by decide)
  · exfalso; rw [h] at hb; dsimp only at hb; exact absurd hb (by decide)

open PhaseCertArrLook in
/-- An `off`/`mid` robot without *Compute* stands. -/
theorem lp_stand {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (m : ℕ) (l : Fin k)
    (hev : r.ev m = .look l) (hom : colAt r m l = cOff ∨ colAt r m l = cMid)
    (hnc : ∀ v, m < v → v < t → r.ev v ≠ .compute l) :
    ∀ w, m ≤ w → w ≤ t → r.posAt w l = r.posAt m l := by
  intro w hw
  induction w, hw using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ w hw ih =>
    intro hwt
    have hcol := PhaseCertArrExp.col_const r l m w hw (fun v a b => by
      rcases eq_or_lt_of_le a with rfl | a
      · rw [hev]; intro h; cases h
      · exact hnc v a (by omega))
    rw [PhaseCertArrStepWinOff.sh_om_still inst r d W.adm w l (by rw [hcol]; exact hom)]
    exact ih (by omega)

open PhaseCertArrLook PhaseCertArrDodge PrefreeGeo in
/-- **A dodger's reservation** (`move1`, `move2`, or a held `move1` output): with its selection *Look*,
every point is as far out as the selection point or `3`; if the robot was above `L_p - 2` at some
time since a selection more than `8` below `L_p`, every point is above `L_p - 2` and `3 / 2` out. -/
theorem lp_dq {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (ht : t₀ ≤ t)
    (l : Fin k) (hc : colAt r t l = cMv1 ∨ colAt r t l = cMv2 ∨
      ((colAt r t l = cOff ∨ colAt r t l = cMid) ∧ ∃ m σ, t₀ ≤ m ∧ m < t ∧ (r.ev m = .look l ∧ (r.state m).phase l = .idle) ∧
        (colAt r m l = cOff ∨ colAt r m l = cMid) ∧ (σ = 1 ∨ σ = -1) ∧
        cxAt r x y m = cxAt r x y t ∧ (∀ v, m < v → v < t → r.ev v ≠ .compute l) ∧
        tgt r t l = (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).2 ∧
        (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).1 = cMv1)) :
    ∃ m σ, DSel r x y t₀ l m t σ ∧ ∀ e : ℝ, (e = 1 ∨ e = -1) →
      0 < e * (r.posAt m l 0 - cxAt r x y t) →
      (∀ q ∈ res r t l, min (e * (r.posAt m l 0 - cxAt r x y t)) 3 ≤ e * (q 0 - cxAt r x y t)) ∧
      ((∃ w, m ≤ w ∧ w ≤ t ∧ lpY r x t₀ - 2 < r.posAt w l 1) → r.posAt m l 1 + 8 < lpY r x t₀ →
        ∀ q ∈ res r t l, lpY r x t₀ - 2 < q 1 ∧ 3 / 2 ≤ e * (q 0 - cxAt r x y t)) := by
  have DW : DgW inst r d x y t₀ t := ⟨W.adm, W.arr, W.win, W.ent, W.h8⟩
  have gl : ∀ m, t₀ ≤ m → m ≤ t → (colAt r m l = cOff ∨ colAt r m l = cMid) →
      r.posAt m l 1 + 5 < lpY r x t₀ := by
    intro m a b h
    rcases (W.arr m a b).2.2.2.2.1.1 l h with h | ⟨h, -⟩ <;> linarith
  rcases hc with hc | hc | ⟨-, m, σ, hm0, hmt, hev, hcm, hσ, hcxm, hnc, htm, hout⟩
  · obtain ⟨m, σ, Z, R⟩ := mv_rec W t ht le_rfl l hc
    have hcx : cxAt r x y m = cxAt r x y t := by unfold cxAt; rw [R.px, R.py]
    have hg := gl m R.h0 R.hlt.le R.om
    refine ⟨m, σ, ⟨R.h0, R.hlt, R.look, R.om, R.hσ, R.two, R.sec, R.dsel, R.out, hcx,
      fun w a b => ?_⟩, fun e he hpos => ?_⟩
    · obtain ⟨a1, -, a3⟩ := hs_seg R.zy (R.seg w a b)
      exact ⟨a1, fun h => a3 (le_antisymm h a1)⟩
    have hZ := lp_outw2 he hpos (by have := R.zout; rwa [hcx] at this)
    have hp : e * (r.posAt m l 0 - cxAt r x y t) ≤ e * (r.posAt t l 0 - cxAt r x y t) :=
      fl_seg le_rfl hZ (R.seg t R.hlt.le le_rfl)
    refine ⟨fun q hq => ?_, ?_⟩
    · refine fl_seg ((min_le_left _ _).trans hp) ?_ hq
      rcases al_tgt W.adm t l with h | ⟨z, hz, h⟩ | ⟨a, cf, σ', hph, hσ', -, -, h⟩
      · rw [h]; exact (min_le_left _ _).trans hp
      · rw [h, R.mvz z hz]; exact (min_le_left _ _).trans hZ
      · rw [h, hc]
        rcases al_mv1 (flipX σ' (r.posAt t l)) (flipO σ' (gviewF cf l)) with ⟨hT, hb⟩ | hb
        · obtain ⟨m', h1, h2, hcf, -, -, hpx, hpy⟩ := dg_dsnap DW t ht le_rfl l a cf hph
            (by rw [hc]; decide)
          have hO : gviewF cf l = viewAt r m' l := by rw [hcf]; rfl
          rw [hO] at hT hb ⊢
          obtain ⟨-, hcxv, -⟩ := dg_view DW m' h1 h2.le l hσ' hT
          obtain ⟨hcm', -⟩ := al_cx r x y hpx hpy
          rw [← hcm'] at hcxv
          rw [hb]
          show _ ≤ e * (flipX σ' !₂[_, _] 0 - _)
          rw [flip_apply0, dg_v0, hcxv, flip_apply0, al_sgn hσ' he (lt_of_lt_of_le hpos hp)]
          have hss := sq_sigma hσ'
          have hee := sq_sigma he
          have : e * (σ' * (σ' * cxAt r x y t + 3 * (σ' * e)) - cxAt r x y t) = 3 := by
            linear_combination (e * cxAt r x y t + 3 * e * e) * hss + 3 * hee
          rw [this]; exact min_le_right _ _
        · rw [hb]
          show _ ≤ e * (flipX σ' (flipX σ' (r.posAt t l)) 0 - _)
          rw [Bridge.fb_flip_flip hσ']; exact (min_le_left _ _).trans hp
    · rintro ⟨w, a, b, h⟩ -
      obtain ⟨-, a2, -⟩ := hs_seg R.zy (R.seg w a b)
      linarith
  · obtain ⟨m, s', σ, Z, e0, R2⟩ := mv2_rec W t ht le_rfl l hc
    have R := R2.rec1
    have hms := R.hlt
    have hst := R2.hs
    have hcx : cxAt r x y m = cxAt r x y t := by
      obtain ⟨b1, b2⟩ := R2.pst t hst.le le_rfl
      unfold cxAt; rw [b1, b2, R.px, R.py]
    have hg := gl m R.h0 (by omega) R.om
    refine ⟨m, σ, ⟨R.h0, by omega, R.look, R.om, R.hσ, R.two, R.sec, R.dsel, R.out, hcx,
      fun w a b => ?_⟩, fun e he hpos => ?_⟩
    · rcases le_or_gt w s' with h | h
      · obtain ⟨a1, -, a3⟩ := hs_seg R.zy (R.seg w a h)
        exact ⟨a1, fun h => a3 (le_antisymm h a1)⟩
      · have := (R2.mono w h.le b).1
        rw [R.zy] at this
        exact ⟨by linarith, fun h => by linarith⟩
    have hout0 := R.zout
    rw [hcx] at hout0
    have hZ := lp_outw2 he hpos hout0
    have hee : e0 = e := PhaseCertPostLookMv.pm_sgn_eq he R2.he (by linarith) R2.side
    have hseg := R2.seg
    rw [hee] at hseg
    have h3 : e * ((!₂[cxAt r x y t + 3 * e, lpY r x t₀ + 1] : P) 0 - cxAt r x y t) = 3 := by
      rw [dg_v0]; rcases he with rfl | rfl <;> ring
    have hp : min (e * (r.posAt m l 0 - cxAt r x y t)) 3 ≤ e * (r.posAt t l 0 - cxAt r x y t) :=
      fl_seg ((min_le_left _ _).trans hZ) (by rw [h3]; exact min_le_right _ _) hseg
    have hp0 : 0 < e * (r.posAt t l 0 - cxAt r x y t) :=
      lt_of_lt_of_le (lt_min hpos (by norm_num)) hp
    have htg := lp_tgt3 W t ht le_rfl l (Or.inl hc) e he hp0
    refine ⟨fun q hq => ?_, ?_⟩
    · refine fl_seg hp ?_ hq
      rcases htg with h | h
      · rw [h]; exact hp
      · exact (min_le_right _ _).trans h
    · rintro ⟨w, a, b, h⟩ h8 q hq
      have hsw : s' < w := by
        by_contra hh
        push Not at hh
        obtain ⟨-, a2, -⟩ := hs_seg R.zy (R.seg w a hh)
        linarith
      have hpt : lpY r x t₀ - 2 < r.posAt t l 1 := lt_of_lt_of_le h (R2.mono w hsw.le b).2
      refine ⟨?_, ?_⟩
      · have h2 := al_high W t ht le_rfl l (Or.inl hc) hpt
        have hlo := fl_res_hi r t l (min (r.posAt t l 1) (tgt r t l 1)) (min_le_left _ _)
          (min_le_right _ _) q hq
        exact lt_of_lt_of_le (lt_min hpt h2) hlo
      · have hpp : 3 / 2 ≤ e * (r.posAt t l 0 - cxAt r x y t) := by
          obtain ⟨τ, τ0, τ1, hτ⟩ := PhaseCertArrExp.seg_coord hseg
          have h1 := hτ 1
          rw [dg_v1, R.zy] at h1
          have hτ2 : 1 / 2 ≤ τ := by
            by_contra hh; push Not at hh
            nlinarith [mul_pos (show 0 < 1 / 2 - τ by linarith)
              (show 0 < lpY r x t₀ - 5 - r.posAt m l 1 - 3 by linarith)]
          have e1 : e * (r.posAt t l 0 - cxAt r x y t) =
              (1 - τ) * (e * (Z 0 - cxAt r x y t)) + τ * 3 := by
            rw [hτ 0, dg_v0]
            have hee' := sq_sigma he
            linear_combination (3 * τ) * hee'
          rw [e1]
          have := mul_nonneg (show 0 ≤ 1 - τ by linarith) (show 0 ≤ e * (Z 0 - cxAt r x y t) by linarith)
          linarith
        refine fl_seg hpp ?_ hq
        rcases htg with h | h
        · rw [h]; exact hpp
        · linarith
  · have hst := lp_stand W m l hev.1 hcm hnc
    obtain ⟨hT, hsec, hD, hln⟩ := lp_dlean W m hm0 hmt.le l hcm σ hσ hout
    refine ⟨m, σ, ⟨hm0, hmt, hev.1, hcm, hσ, hT, hsec, hD, hout, hcxm, fun w a b => ?_⟩,
      fun e he hpos => ⟨fun q hq => ?_, ?_⟩⟩
    · rw [hst w a b]; exact ⟨le_rfl, fun _ => rfl⟩
    · refine (min_le_left _ _).trans (fl_seg (by rw [hst t hmt.le le_rfl]) ?_ hq)
      have := hln e he (by rw [hcxm]; exact hpos)
      rw [hcxm] at this
      rw [htm]; exact this
    · rintro ⟨w, a, b, h⟩ -
      rw [hst w a b] at h
      linarith [gl m hm0 hmt.le hcm]

open PhaseCertArrLook PrefreeGeo in
/-- **A waiting robot against a `move1` robot** `j` (record `R` up to `t`, side `e`): a held dodge
selection, or every point of the reservation is more than `2` below `j`'s landing height, or it is
at least `7 / 2` out on the other side. -/
theorem lp_dw {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (ht : t₀ ≤ t)
    (j l : Fin k) (hjl : j ≠ l) (hjx : j ≠ x) (hjy : j ≠ y) (hlx : l ≠ x) (hly : l ≠ y)
    (m : ℕ) (σ : ℝ) (Z : P) (R : MRec r x y t₀ j m t σ Z) (e : ℝ) (he : e = 1 ∨ e = -1)
    (hje : 0 < e * (r.posAt m j 0 - cxAt r x y t)) (hw : colAt r t l ∈ waitingCol) :
    ((colAt r t l = cOff ∨ colAt r t l = cMid) ∧ ∃ m σ, t₀ ≤ m ∧ m < t ∧ (r.ev m = .look l ∧ (r.state m).phase l = .idle) ∧
        (colAt r m l = cOff ∨ colAt r m l = cMid) ∧ (σ = 1 ∨ σ = -1) ∧
        cxAt r x y m = cxAt r x y t ∧ (∀ v, m < v → v < t → r.ev v ≠ .compute l) ∧
        tgt r t l = (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).2 ∧
        (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).1 = cMv1) ∨
    ∀ q ∈ res r t l, q 1 + 2 < Z 1 ∨ 7 / 2 ≤ -e * (q 0 - cxAt r x y t) := by
  have hR7 := al_rad W t ht le_rfl
  have hm0 := R.h0
  have hmt := R.hlt
  have hne' : -e = 1 ∨ -e = -1 := by rcases he with rfl | rfl <;> norm_num
  -- a held selecting *Look* that does not dodge outputs an aligning colour
  have split : ∀ c : Col, c ∈ ({cAlign1, cMv1, cAlign1o} : Finset Col) →
      c = cMv1 ∨ (c = cAlign1 ∨ c = cAlign1o) := by decide
  have hgj : r.posAt m j 1 + 5 < lpY r x t₀ := by
    rcases (W.arr m hm0 hmt.le).2.2.2.2.1.1 j R.om with h | ⟨h, -⟩ <;> linarith
  have hcm : cxAt r x y m = cxAt r x y t := by unfold cxAt; rw [R.px, R.py]
  have hrm : radAt r x y m = radAt r x y t := by unfold radAt; rw [R.px, R.py]
  rcases lp_rec W l hlx hly hw with ⟨u, hu⟩ | ⟨hoff, hp⟩
  · obtain ⟨sl, σl, Rl⟩ := eq_rec W l u hu.1 hu.2.1 hu.2.2.1
    have hut := hu.2.1
    have hslu := Rl.hlt
    have Hl := lp_h W l hlx hly hw u sl σl hu Rl
    have hSH := (win_selHist (W.win t ht le_rfl)).1 l u hw hu
    rw [Rl.still u hslu.le le_rfl] at hSH
    -- the held snapshots of a landed robot
    have hpend : (colAt r t l = cOff ∨ colAt r t l = cMid) → tgt r t l = r.posAt t l ∨
        ∃ m σ, t₀ ≤ m ∧ m < t ∧ (r.ev m = .look l ∧ (r.state m).phase l = .idle) ∧
        (colAt r m l = cOff ∨ colAt r m l = cMid) ∧ (σ = 1 ∨ σ = -1) ∧
        cxAt r x y m = cxAt r x y t ∧ (∀ v, m < v → v < t → r.ev v ≠ .compute l) ∧
        tgt r t l = (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).2 ∧
        (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).1 = cMv1 := by
      intro hc
      rcases lp_held W ht l hc with h | ⟨m', σ', a0, a1, hev, hcm', hσ', hpm, hcxm, -, hnc, htm, ho⟩
      · exact Or.inl h
      right
      refine ⟨m', σ', a0, a1, hev, hcm', hσ', hcxm, hnc, htm, ?_⟩
      rcases split _ ho with h | h
      · exact h
      exfalso
      have hum : u < m' := by
        rcases lt_trichotomy u m' with h | h | h
        · exact h
        · exfalso
          have := hu.2.2.1.1; rw [h, hev.1] at this; cases this
        · exact absurd hu.2.2.1.1 (hnc u h hut)
      have h1 := eq_hold W m' a0 a1.le l hcm' σ' hσ' h sl Rl.h0 (by omega)
      have h2 := hSH.2.2.2 (Or.inr (by rcases hc with h | h <;> rw [h] <;> decide))
      rw [hpm, ← h1] at h2; linarith
    -- the target, when it is not a dodge selection
    by_cases hD : (colAt r t l = cOff ∨ colAt r t l = cMid) ∧ ∃ m σ, t₀ ≤ m ∧ m < t ∧
        (r.ev m = .look l ∧ (r.state m).phase l = .idle) ∧
        (colAt r m l = cOff ∨ colAt r m l = cMid) ∧ (σ = 1 ∨ σ = -1) ∧
        cxAt r x y m = cxAt r x y t ∧ (∀ v, m < v → v < t → r.ev v ≠ .compute l) ∧
        tgt r t l = (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).2 ∧
        (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).1 = cMv1
    · exact Or.inl hD
    right
    have hq : (colAt r t l = cOff ∨ colAt r t l = cMid) → tgt r t l = r.posAt t l := fun hc => by
      rcases hpend hc with h | h
      · exact h
      · exact absurd ⟨hc, h⟩ hD
    rcases (lp_mv W j l hjl hjx hjy m σ Z R hlx hly hw u sl σl hu Rl).2 with h |
      ⟨-, ol, Cl, s, hs, hlR, hjn⟩
    · -- far below
      intro q hqr
      left
      have htg : tgt r t l 1 ≤ r.posAt sl l 1 + 3 := by
        rcases al_tgt W.adm t l with h | ⟨z, hz, h⟩ | ⟨a, cf, σ', hph, hσ', -, -, h⟩
        · rw [h]; exact (Hl t ht le_rfl).2
        · rw [h, hSH.2.2.1 z hz]
        · rcases lp_wait _ hw with hc | hc | hc | hc | hc
          · rw [hq (Or.inl hc)]; exact (Hl t ht le_rfl).2
          · rw [hq (Or.inr hc)]; exact (Hl t ht le_rfl).2
          · rw [h, hc]
            rcases al_al1 (flipX σ' (r.posAt t l)) cAlign1 (Or.inl rfl) (flipO σ' (gviewF cf l))
              with ⟨-, hb⟩ | hb <;> rw [hb]
            · show flipX σ' !₂[_, _] 1 ≤ _
              rw [flip_apply1, PhaseCertArrDodge.dg_v1, flip_apply1]; exact (Hl t ht le_rfl).2
            · show flipX σ' (flipX σ' _) 1 ≤ _
              rw [flip_apply1, flip_apply1]; exact (Hl t ht le_rfl).2
          · rw [h, hc]
            rcases al_al1 (flipX σ' (r.posAt t l)) cAlign1o (Or.inr rfl) (flipO σ' (gviewF cf l))
              with ⟨-, hb⟩ | hb <;> rw [hb]
            · show flipX σ' !₂[_, _] 1 ≤ _
              rw [flip_apply1, PhaseCertArrDodge.dg_v1, flip_apply1]; exact (Hl t ht le_rfl).2
            · show flipX σ' (flipX σ' _) 1 ≤ _
              rw [flip_apply1, flip_apply1]; exact (Hl t ht le_rfl).2
          · rw [h, hc, PhaseCertArrStepWinOff.sh_al2]
            show flipX σ' (flipX σ' _) 1 ≤ _
            rw [flip_apply1, flip_apply1]; exact (Hl t ht le_rfl).2
      have := PhaseCertArrDodge.dg_seg_lt 0 1 (Z 1 - 2)
        (by rw [R.zy]; linarith [(Hl t ht le_rfl).2]) (by rw [R.zy]; linarith) hqr
      linarith
    · -- landed or landing on the other side
      obtain ⟨hno, hlp, hlm⟩ := lp_land W l hlx hly hw u sl σl hu Rl ol _ _ s hs hR7
        (fun w h1 h2 => Cl w (by omega) h2) hlR t hut le_rfl
      have hes : s = -e := by
        rcases he with rfl | rfl <;> rcases hs with rfl | rfl <;> first | rfl | norm_num
        all_goals exfalso; linarith
      have htg : 7 / 2 ≤ s * (tgt r t l 0 - cxAt r x y t) := by
        rcases al_tgt W.adm t l with h | ⟨z, hz, h⟩ | ⟨a, cf, σ', hph, hσ', -, -, h⟩
        · rw [h]; linarith
        · rw [h]; linarith [hlm z hz]
        · have h' : tgt r t l = (gRule σ' (r.posAt t l) (colAt r t l) (gviewF cf l)).2 := h
          rcases lp_wait _ hw with hc | hc | hc | hc | hc
          · rw [hq (Or.inl hc)]; linarith
          · rw [hq (Or.inr hc)]; linarith
          · rw [hc] at h'
            rcases lp_half W t ht le_rfl l a cf hph hc σ' hσ' with h2 | ⟨p, hpp, hsd, h2⟩
            · rw [h', h2]; linarith
            · have := eq_side_R hs (by linarith) (by linarith) (eq_piv_R r x y t p hpp) hsd
              rw [h', h2, PhaseCertArrDodge.dg_v0]; linarith
          · exact absurd hc hno
          · rw [hc] at h'
            rw [h', fl_gfix hσ' _ _ _ (congrArg Prod.snd (PhaseCertArrStepWinOff.sh_al2 _ _))]
            linarith
      intro q hqr
      right
      rw [← hes]
      exact fl_seg (by linarith) htg hqr
  · -- `l` has never left `off`/`mid`
    have hc := hoff t ht le_rfl
    have hl5 : r.posAt t l 1 + 5 < lpY r x t₀ := by
      rcases (W.arr t ht le_rfl).2.2.2.2.1.1 l hc with h | ⟨h, -⟩ <;> linarith
    have hle : r.posAt t l 1 ≤ r.posAt m j 1 := by
      have := al_low W m hm0 hmt.le j R.hσ R.two R.sec l
      rw [hp m hm0 hmt.le] at this
      rcases this with h | h <;> linarith
    rcases lp_held W ht l hc with h1 | ⟨m', σ', a0, a1, hev, hcm', hσ', hpm, hcxm, hrm', hnc, htm,
      ho⟩
    · right
      intro q hq
      left
      have : q ∈ segment ℝ (r.posAt t l) (r.posAt t l) := by unfold res at hq; rwa [h1] at hq
      rw [segment_same] at this
      rw [Set.mem_singleton_iff.1 this, R.zy]; linarith
    rcases split _ ho with h | hal
    · exact Or.inl ⟨hc, m', σ', a0, a1, hev, hcm', hσ', hcxm, hnc, htm, h⟩
    right
    -- a held alignment selection
    have hb : (bRule (flipX σ' (r.posAt m' l)) (colAt r m' l) (flipO σ' (viewAt r m' l))).1 =
        cAlign1 ∨ (bRule (flipX σ' (r.posAt m' l)) (colAt r m' l) (flipO σ' (viewAt r m' l))).1 =
        cAlign1o := hal
    obtain ⟨hT, hlow, hsec, hr⟩ := al_off _ _ _ hcm' (by
      rcases hb with h | h <;> rw [h] <;> decide)
    rcases hr with ⟨-, h⟩ | ⟨hAS, -, hrule⟩
    · exfalso; rw [h] at hb; dsimp only at hb
      rcases hb with h | h <;> exact absurd h (by decide)
    have htm' : tgt r t l = flipX σ' (bRule (flipX σ' (r.posAt m' l)) (colAt r m' l)
        (flipO σ' (viewAt r m' l))).2 := htm
    have htg1 : tgt r t l 1 = r.posAt t l 1 + 3 := by
      rw [htm, hpm]; exact (c1_view _ _ _ hcm' σ' ho).2.2.2
    by_cases hlv : r.posAt t l 1 + 2 < r.posAt m j 1
    · intro q hq
      left
      have := PhaseCertArrDodge.dg_seg_lt 0 1 (Z 1 - 2)
        (by rw [R.zy]; linarith) (by rw [R.zy, htg1]; linarith) hq
      linarith
    push Not at hlv
    -- `j` had not landed, both stand on one line at `m'`
    have hjm' : r.posAt m' j = r.posAt m j ∧ r.posAt m j 1 = r.posAt t l 1 := by
      have hlo := al_low W m' a0 a1.le l hσ' hT hsec j
      rw [← hpm] at hlo
      have hwm : colAt r m j ∈ waitingCol := by rcases R.om with h | h <;> rw [h] <;> decide
      rcases le_or_gt m m' with h | h
      · obtain ⟨b1, b2, b3⟩ := hs_seg R.zy (R.seg m' h a1.le)
        rcases hlo with h' | h'
        · exact ⟨b3 (by linarith), by linarith⟩
        · exfalso; linarith
      · rcases lp_rec (lp_mono W m hmt.le) j hjx hjy hwm with ⟨u, hu⟩ | ⟨-, hpj⟩
        · exfalso
          obtain ⟨sj, σj, Rj⟩ := eq_rec W j u hu.1 (by have := hu.2.1; omega) hu.2.2.1
          have hj3 := ((win_selHist (W.win m hm0 hmt.le)).1 j u hwm hu).2.2.2 (Or.inr (by
            rcases R.om with h | h <;> rw [h] <;> decide))
          rw [Rj.still u Rj.hlt.le le_rfl] at hj3
          have hsju := Rj.hlt
          have hum := hu.2.1
          have := al_low W sj Rj.h0 (by omega) j Rj.hσ Rj.two Rj.sec l
          rw [hp sj Rj.h0 (by omega)] at this
          rcases this with h | h <;> linarith
        · have e1 := hpj m' a0 h.le
          refine ⟨e1, ?_⟩
          rw [e1] at hlo
          rcases hlo with h' | h' <;> linarith
    obtain ⟨e1, e2⟩ := hjm'
    obtain ⟨e3, Sl⟩ := ln_sel W m' a0 a1.le l hcm' σ' hσ' hal
    have hne : m ≠ m' := by
      intro h; have h1 := R.look; rw [h, hev.1] at h1; injection h1 with h1; exact hjl h1.symm
    have Hl := ln_held W l m' t a0 le_rfl hev.1 hev.2 hnc σ' hσ' hcm' ho
    exact (ln_dodge W l j hjl m' t m a0 Sl R le_rfl a1.le hne e1 (by rw [e2, hpm])
      (fun w a b => (Hl w a (b.trans hmt.le)).2.2)).elim

/-- Coordinates on the way from `Z` to `h2` of side `e`. -/
theorem lp_zf {Z z : P} {c Y e : ℝ} (he : e = 1 ∨ e = -1) (hje : 0 < e * (Z 0 - c))
    (hY : Z 1 < Y + 1) (hz : z ∈ segment ℝ Z !₂[c + 3 * e, Y + 1]) :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧ e * (z 0 - c) = (1 - τ) * (e * (Z 0 - c)) + τ * 3 ∧
      z 1 = (1 - τ) * Z 1 + τ * (Y + 1) ∧ (τ = 0 → z = Z) ∧ 0 < e * (z 0 - c) ∧
      z 1 ≤ Y + 1 ∧ Z 1 ≤ z 1 := by
  have hee := sq_sigma he
  obtain ⟨τ, τ0, τ1, hτ⟩ := PhaseCertArrExp.seg_coord hz
  have hz0 : e * (z 0 - c) = (1 - τ) * (e * (Z 0 - c)) + τ * 3 := by
    rw [hτ 0, PhaseCertArrDodge.dg_v0]; linear_combination (3 * τ) * hee
  have hz1 : z 1 = (1 - τ) * Z 1 + τ * (Y + 1) := by
    rw [hτ 1, PhaseCertArrDodge.dg_v1]; ring
  refine ⟨τ, τ0, τ1, hz0, hz1, fun h0 => ?_, ?_, by rw [hz1]; nlinarith, by rw [hz1]; nlinarith⟩
  · apply point_ext
    · rw [hτ 0, h0]; ring
    · rw [hτ 1, h0]; ring
  · rw [hz0]
    rcases eq_or_lt_of_le τ0 with h | h
    · rw [← h]; linarith
    · have := mul_nonneg (show 0 ≤ 1 - τ by linarith) hje.le
      linarith

open PhaseCertArrLook PhaseCertArrDodge PhaseCertPostLookMv in
/-- **The way to `h2` clears both pivots.** -/
theorem lp_dpiv {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (ht : t₀ ≤ t)
    (j l : Fin k) (hcj : colAt r t j = cMv1) (hPF : AlPF r x y t) (m : ℕ) (σ : ℝ) (Z : P)
    (R : MRec r x y t₀ j m t σ Z) (e : ℝ) (he : e = 1 ∨ e = -1)
    (hje : 0 < e * (Z 0 - cxAt r x y t)) (hpj : 0 < e * (r.posAt t j 0 - cxAt r x y t))
    (hp : l = x ∨ l = y) (z q : P)
    (hz : z ∈ segment ℝ Z !₂[cxAt r x y t + 3 * e, lpY r x t₀ + 1]) (hq' : q ∈ res r t l) :
    2 < dist z q := by
  have hPt := (W.arr t ht le_rfl).2.2.1
  have hR7 := al_rad W t ht le_rfl
  have hee := sq_sigma he
  have hdx := pm_dx he z q
  have hZ2 : Z 1 < lpY r x t₀ + 1 := by
    have := (W.arr m R.h0 R.hlt.le).2.2.2.2.1.1 j R.om
    rw [R.zy]; rcases this with h | ⟨h, -⟩ <;> linarith
  obtain ⟨-, -, -, -, -, -, hzpos, -⟩ := lp_zf he hje hZ2 hz
  have hcl : colAt r t l = cPivot ∨ colAt r t l = cPrefree ∨ colAt r t l = cFree := by
    rcases hp with h | h <;> rw [h]
    exacts [hPF.1, hPF.2]
  have hqp : q = r.posAt t l := by
    unfold res at hq'; rw [lp_pivrest W t l hcl, segment_same] at hq'
    exact Set.mem_singleton_iff.1 hq'
  have hq1 : q 1 = lpY r x t₀ := by
    rw [hqp]; rcases hp with h | h <;> rw [h]
    exacts [hPt.2.2.1, hPt.2.2.2.1]
  have hsq := eq_piv_R r x y t l hp
  rw [← hqp] at hsq
  have h0 : (e * (q 0 - cxAt r x y t) - radAt r x y t) *
      (e * (q 0 - cxAt r x y t) + radAt r x y t) = 0 := by
    linear_combination hsq + (q 0 - cxAt r x y t) ^ 2 * hee
  rcases mul_eq_zero.1 h0 with h | h
  · have hreg : ∃ A V, DgAW (radAt r x y t) A V ∧ e * (Z 0 - cxAt r x y t) < V ∧
        Z 1 + A < lpY r x t₀ := by
      obtain ⟨e', A, V, he', hAV, hp1, hp2⟩ := lp_reg W t ht le_rfl j hcj
      have hee' := pm_sgn_eq he he' hpj hp1.1
      rw [hee'] at hp1 hp2
      have : DgReg (cxAt r x y t) (lpY r x t₀) e A V Z := by
        by_cases hm : ∃ z' : P, (r.state t).phase j = .moving z'
        · obtain ⟨z', hz'⟩ := hm
          rw [← R.mvz z' hz']; exact hp2 z' hz'
        · push Not at hm
          rw [← R.idz hm]; exact hp1
      exact ⟨A, V, hAV, this.2.2, this.2.1⟩
    obtain ⟨A, V, hAV, hV, hA⟩ := hreg
    exact lp_wide he hR7 hAV hV hA hz (by linarith) hq1
  · have : e * (z 0 - q 0) = e * (z 0 - cxAt r x y t) - e * (q 0 - cxAt r x y t) := by ring
    linarith

open PhaseCertArrLook PhaseCertArrDodge PhaseCertPostLookMv PrefreeGeo in
/-- **The way to `h2` clears the dodger of the other side.** -/
theorem lp_ddodge {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (ht : t₀ ≤ t)
    (hinv : ∀ s ≤ t, Inv r s) (j l : Fin k) (hlj : l ≠ j)
    (hjx : j ≠ x) (hjy : j ≠ y) (hlx : l ≠ x) (hly : l ≠ y)
    (m : ℕ) (σ : ℝ) (Z : P) (R : MRec r x y t₀ j m t σ Z) (hZres : Z ∈ res r t j) (e : ℝ)
    (he : e = 1 ∨ e = -1) (hje : 0 < e * (Z 0 - cxAt r x y t))
    (hje0 : 0 < e * (r.posAt m j 0 - cxAt r x y t))
    (hjZ' : e * (r.posAt m j 0 - cxAt r x y t) ≤ e * (Z 0 - cxAt r x y t)) (z q : P)
    (hz : z ∈ segment ℝ Z !₂[cxAt r x y t + 3 * e, lpY r x t₀ + 1]) (hq' : q ∈ res r t l)
    (hc : (colAt r t l = cMv1 ∨ colAt r t l = cMv2 ∨
      ((colAt r t l = cOff ∨ colAt r t l = cMid) ∧ ∃ m σ, t₀ ≤ m ∧ m < t ∧ (r.ev m = .look l ∧ (r.state m).phase l = .idle) ∧
        (colAt r m l = cOff ∨ colAt r m l = cMid) ∧ (σ = 1 ∨ σ = -1) ∧
        cxAt r x y m = cxAt r x y t ∧ (∀ v, m < v → v < t → r.ev v ≠ .compute l) ∧
        tgt r t l = (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).2 ∧
        (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).1 = cMv1)))
    (hopp : e * (r.posAt t l 0 - cxAt r x y t) ≤ 0) :
    2 ≤ dist z q ∧ ((z = Z ∧ q = r.posAt t l) ∨ 2 < dist z q) := by
  have hm0 := R.h0
  have hmt := R.hlt
  have hcm : cxAt r x y m = cxAt r x y t := by unfold cxAt; rw [R.px, R.py]
  have hgj : r.posAt m j 1 + 5 < lpY r x t₀ := by
    rcases (W.arr m hm0 hmt.le).2.2.2.2.1.1 j R.om with h | ⟨h, -⟩ <;> linarith
  have hZ1 := R.zy
  have hdx := pm_dx he z q
  have hdy := fl_dy z q
  have strict : 2 < dist z q → 2 ≤ dist z q ∧ ((z = Z ∧ q = r.posAt t l) ∨ 2 < dist z q) :=
    fun h => ⟨h.le, Or.inr h⟩
  obtain ⟨τ, τ0, τ1, hz0, hz1, hzZ0, hzpos, hzle, hzge⟩ := lp_zf he hje (by linarith) hz
  have hne' : -e = 1 ∨ -e = -1 := by rcases he with rfl | rfl <;> norm_num
  obtain ⟨ml, σl, Dl, hql⟩ := lp_dq W ht l hc
  have Dj : DSel r x y t₀ j m t σ := ⟨hm0, hmt, R.look, R.om, R.hσ, R.two, R.sec, R.dsel, R.out,
    hcm, fun w a b => by
      obtain ⟨a1, -, a3⟩ := hs_seg R.zy (R.seg w a b)
      exact ⟨a1, fun h => a3 (le_antisymm h a1)⟩⟩
  have hb : 0 < -e * (r.posAt ml l 0 - cxAt r x y t) := by
    obtain ⟨e', he', h1⟩ := al_side (Dl.ne W)
    rcases al_eq_or he' he with h | h
    · exfalso
      rw [h] at h1
      have := (hql e he h1).1 _ (left_mem_segment ℝ _ _)
      have h3 := lt_min h1 (show (0 : ℝ) < 3 by norm_num)
      linarith
    · rw [h] at h1; exact h1
  obtain ⟨hq1, hq2⟩ := hql (-e) hne' hb
  have hqb := hq1 q hq'
  have hsum : e * (z 0 - q 0) = e * (z 0 - cxAt r x y t) + -e * (q 0 - cxAt r x y t) := by ring
  have hqpos : 0 < -e * (q 0 - cxAt r x y t) :=
    lt_of_lt_of_le (lt_min hb (by norm_num)) hqb
  rcases lp_dd W hinv j l hlj.symm hjx hjy hlx hly m ml σ σl Dj Dl (fun w a b => by
      obtain ⟨-, a2, -⟩ := hs_seg R.zy (R.seg w a b); linarith) e he hje0 hb with
    h | h | h | ⟨hlt, hh, h8j, h8l⟩
  · by_cases ha3 : 3 ≤ e * (Z 0 - cxAt r x y t)
    · have : 3 ≤ e * (z 0 - cxAt r x y t) := by rw [hz0]; nlinarith
      exact strict (by linarith)
    push Not at ha3
    by_cases hb3 : 3 ≤ -e * (r.posAt ml l 0 - cxAt r x y t)
    · rw [min_eq_right hb3] at hqb
      exact strict (by linarith)
    push Not at hb3
    rw [min_eq_left hb3.le] at hqb
    rcases eq_or_lt_of_le τ0 with h0 | h0
    · have hzZ : z = Z := hzZ0 h0.symm
      rw [hzZ]
      obtain ⟨i1, i2⟩ := hinv t le_rfl j l hlj.symm Z hZres q hq'
      refine ⟨i1, ?_⟩
      rcases i2 with ⟨-, i2⟩ | i2
      · exact Or.inl ⟨rfl, i2⟩
      · exact Or.inr i2
    · have : e * (Z 0 - cxAt r x y t) < e * (z 0 - cxAt r x y t) := by
        rw [hz0]; nlinarith [mul_pos h0 (show 0 < 3 - e * (Z 0 - cxAt r x y t) by linarith)]
      exact strict (by linarith)
  · have : 3 ≤ e * (z 0 - cxAt r x y t) := by rw [hz0]; nlinarith
    exact strict (by linarith)
  · rw [min_eq_right (by linarith)] at hqb
    exact strict (by linarith)
  · obtain ⟨hq3, hq4⟩ := hq2 ⟨m, hlt.le, hmt.le, hh⟩ h8l q hq'
    by_cases hz4 : z 1 ≤ lpY r x t₀ - 4
    · have : 2 < |z 1 - q 1| := by rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
      exact strict (by linarith)
    push Not at hz4
    have hτ6 : 1 / 6 < τ := by
      by_contra hh'; push Not at hh'
      rw [hz1] at hz4
      nlinarith
    have : 1 / 2 < e * (z 0 - cxAt r x y t) := by
      rw [hz0]
      have := mul_nonneg (show 0 ≤ 1 - τ by linarith) hje.le
      linarith
    exact strict (by linarith)

open PhaseCertArrLook PhaseCertArrDodge PhaseCertPostLookMv PrefreeGeo in
/-- **The way to `h2` clears every `vertex` robot** (by height, and by `DodgeExcl` at `h2`). -/
theorem lp_dvert {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (ht : t₀ ≤ t)
    (j l : Fin k) (hlj : l ≠ j) (hcj : colAt r t j = cMv1) (Z : P) (e : ℝ)
    (he : e = 1 ∨ e = -1) (hje : 0 < e * (Z 0 - cxAt r x y t)) (hZ2 : Z 1 < lpY r x t₀ + 1)
    (hpj : 0 < e * (r.posAt t j 0 - cxAt r x y t)) (z q : P)
    (hz : z ∈ segment ℝ Z !₂[cxAt r x y t + 3 * e, lpY r x t₀ + 1]) (hq' : q ∈ res r t l)
    (hc : colAt r t l = cVertex) : 2 < dist z q := by
  have DW : DgW inst r d x y t₀ t := ⟨W.adm, W.arr, W.win, W.ent, W.h8⟩
  have hR7 := al_rad W t ht le_rfl
  have hee := sq_sigma he
  have hdx := pm_dx he z q
  have hdy := fl_dy z q
  obtain ⟨τ, τ0, τ1, hz0, hz1, -, hzpos, hzle, hzge⟩ := lp_zf he hje hZ2 hz
  obtain ⟨-, -, -, hDE, -, -, -, -, -, -, -, -, -, hVH⟩ := W.win t ht le_rfl
  obtain ⟨v1, v2⟩ := hVH.1 l (by rw [hc]; decide)
  have htg : lpY r x t₀ + 3 ≤ tgt r t l 1 := by
    rcases al_tgt W.adm t l with h | ⟨z', hz', h⟩ | ⟨a, cf, σ', hph, hσ', -, -, h⟩
    · rw [h]; exact v1
    · rw [h]; exact v2 z' hz'
    · rw [h, flip_apply1, hc, al_vertex, flip_apply1]; exact v1
  have hq3 := fl_res_hi r t l _ v1 htg q hq'
  by_cases hz4 : z 1 < lpY r x t₀ + 1
  · have : 2 < |z 1 - q 1| := by rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
    linarith
  have hτ' : τ = 1 := by
    push Not at hz4
    rw [hz1] at hz4
    by_contra hn
    have := lt_of_le_of_ne τ1 hn
    nlinarith
  have hzo : e * (z 0 - cxAt r x y t) = 3 := by rw [hz0, hτ']; ring
  rcases pm_resv DW t ht le_rfl j e he (by rw [hcj]; decide) hpj l hlj q hq' with h | h |
    ⟨hqp, hqe, hcirc, h1, -⟩
  · linarith
  · have : e * (z 0 - q 0) = e * (z 0 - cxAt r x y t) - e * (q 0 - cxAt r x y t) := by ring
    linarith
  · -- on the circle, at most `R - 4` high
    obtain ⟨e', he', g1, -, g3⟩ := hDE j (by rw [hcj]; decide)
    rw [pm_sgn_eq he he' hpj g1] at g3
    have g4 := g3 l hc hqe
    rw [← hqp] at hcirc hqe g4
    apply (SegSeg.sq_two_lt dist_nonneg).2
    rw [pc_dist_sq]
    have hz5 : z 1 = lpY r x t₀ + 1 := by rw [hz1, hτ']; ring
    have hsq : (e * (q 0 - cxAt r x y t)) ^ 2 = (q 0 - cxAt r x y t) ^ 2 := by
      linear_combination (q 0 - cxAt r x y t) ^ 2 * hee
    have hx5 : 5 < e * (q 0 - cxAt r x y t) := by
      by_contra hn; push Not at hn
      nlinarith
    have hx2 : 4 < (z 0 - q 0) ^ 2 := by
      have h6 : (e * (z 0 - q 0)) ^ 2 = (z 0 - q 0) ^ 2 := by
        linear_combination (z 0 - q 0) ^ 2 * hee
      have h7 : e * (z 0 - q 0) < -2 := by
        have : e * (z 0 - q 0) = e * (z 0 - cxAt r x y t) - e * (q 0 - cxAt r x y t) := by ring
        linarith
      rw [← h6]; nlinarith
    nlinarith [sq_nonneg (z 1 - q 1)]

open PhaseCertArrLook PhaseCertArrDodge PhaseCertPostLookMv in
/-- A `move1` robot arrives at its landing point. -/
theorem lp_arr {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t)
    (j : Fin k) (hev : r.ev t = .arrive j) (m : ℕ) (σ : ℝ) (Z : P) (R : MRec r x y t₀ j m t σ Z) :
    r.posAt (t + 1) j = Z ∧ Z ∈ res r t j := by
  rcases al_rstep inst r d W.adm t j with ⟨hp, -, hph⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨z', q', h, -⟩ |
    ⟨z', -, hph, hp, -, -⟩
  · by_cases hm : ∃ z' : P, (r.state t).phase j = .moving z'
    · exfalso
      obtain ⟨z', hz'⟩ := hm
      rcases si_cases (r.state t) (r.adv t) (r.ev t) j (r.state (t + 1)) rfl with
        ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨y', q', h, -⟩ | ⟨y', -, -, -, h⟩
      · obtain ⟨-, hstep⟩ : True ∧ (r.state (t + 1)).phase j = .idle := by
          refine ⟨trivial, ?_⟩
          have e1 : r.state (t + 1) = (r.state t).run _ _ (r.adv t) (r.ev t) := rfl
          rw [e1, hev]
          simp [Assemble.PlaneEvents.EState.run, hz']
        rw [hph, hz'] at hstep; cases hstep
      · rw [hev] at h; cases h
      · rw [hev] at h; cases h
      · rw [hev] at h; cases h
      · rw [hph, hz'] at h; cases h
    · push Not at hm
      have := R.idz hm
      exact ⟨by rw [hp]; exact this, by rw [← this]; exact left_mem_segment ℝ _ _⟩
  · rw [hev] at h; cases h
  · rw [hev] at h; cases h
  · rw [hev] at h; cases h
  · have := R.mvz z' hph
    refine ⟨by rw [hp]; exact this, ?_⟩
    have htz : tgt r t j = z' := by unfold tgt; rw [hph]
    rw [← this, ← htz]; exact right_mem_segment ℝ _ _

open PhaseCertArrLook PhaseCertArrDodge PhaseCertPostLookMv PrefreeGeo in
/-- **Stale clearance, dodger part** (PROVED): the way to `h2` of a `move1` robot `j` arriving at
its landing point at `t` is clear of every other reservation.  Pivots by the region (`lp_wide`),
arc robots by height, `move3`/`move4` robots `3` out on the other side (`lp_out3`), waiting robots
by `lp_dw`, and the other dodger by `lp_dq`, `lp_dd` and `Inv` at the start point. -/
theorem stale_dg {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (ht : t₀ ≤ t)
    (hinv : ∀ s ≤ t, Inv r s) :
    ∀ j, r.ev t = .arrive j → colAt r (t + 1) j = cMv1 → ∀ e : ℝ, (e = 1 ∨ e = -1) →
      0 < e * (r.posAt (t + 1) j 0 - cxAt r x y (t + 1)) → ∀ l, l ≠ j →
      ∀ z ∈ segment ℝ (r.posAt (t + 1) j) !₂[cxAt r x y (t + 1) + 3 * e, lpY r x t₀ + 1],
        ∀ q ∈ res r (t + 1) l, 2 ≤ dist z q ∧
          ((z = r.posAt (t + 1) j ∧ q = r.posAt (t + 1) l) ∨ 2 < dist z q) := by
  intro j hev hcol e he hje l hlj z hz q hq
  have DW : DgW inst r d x y t₀ t := ⟨W.adm, W.arr, W.win, W.ent, W.h8⟩
  have hPF1 := W.h8 (t + 1) (by omega) le_rfl ⟨j, by rw [hcol]; decide⟩
  obtain ⟨hx, hy⟩ := al_pf_step inst r d W.adm hPF1
  have hcx : cxAt r x y (t + 1) = cxAt r x y t := by unfold cxAt; rw [hx, hy]
  have hq' : q ∈ res r t l := (si_res_step r t l (fun h => by rw [hev] at h; cases h.1)).1 hq
  have hpl : r.posAt (t + 1) l = r.posAt t l :=
    (PhaseCertArrExp.unch_of inst r d W.adm t (Or.inr (Or.inr (Or.inr hev))) l hlj).1
  have hcj : colAt r t j = cMv1 := by
    rw [← PhaseCertificate.col_keep r t j (by rw [hev]; intro h; cases h)]; exact hcol
  obtain ⟨m, σ, Z, R⟩ := mv_rec W t ht le_rfl j hcj
  -- the arrival point is `Z`
  have hjZ := lp_arr W j hev m σ Z R
  obtain ⟨hjZ, hZres⟩ := hjZ
  rw [hcx, hjZ] at hje hz
  rw [hjZ, hpl]
  have hPt := (W.arr t ht le_rfl).2.2.1
  have hD := (W.arr t ht le_rfl).2.2.2.2.1
  have hRt := (W.arr t ht le_rfl).2.2.2.1
  have hR7 := al_rad W t ht le_rfl
  have hPF := W.h8 t ht (by omega) ⟨j, by rw [hcj]; decide⟩
  have hjx : j ≠ x := by
    intro h; have := hPt.1; rw [← h, hcj] at this; exact absurd this (by decide)
  have hjy : j ≠ y := by
    intro h; have := hPt.2.1; rw [← h, hcj] at this; exact absurd this (by decide)
  have hm0 := R.h0
  have hmt := R.hlt
  have hcm : cxAt r x y m = cxAt r x y t := by unfold cxAt; rw [R.px, R.py]
  have hgj : r.posAt m j 1 + 5 < lpY r x t₀ := by
    rcases (W.arr m hm0 hmt.le).2.2.2.2.1.1 j R.om with h | ⟨h, -⟩ <;> linarith
  have hZ1 := R.zy
  -- `j`'s side
  obtain ⟨-, hcxv, -⟩ := al_view W m hm0 hmt.le j R.hσ R.two
  have hj0 : r.posAt m j 0 ≠ cxAt r x y t := by
    intro h
    apply R.dsel.1
    rw [hcxv, flip_apply0, h, hcm, sub_self]
    unfold sgn; simp
  have hzo := R.zout
  rw [hcm] at hzo
  have hje0 : 0 < e * (r.posAt m j 0 - cxAt r x y t) := by
    obtain ⟨e', he', h1⟩ := al_side hj0
    have h2 := lp_outw2 he' h1 hzo
    have := pm_sgn_eq he he' hje (by linarith)
    rw [this] at h1; exact h1
  have hjZ' := lp_outw2 he hje0 hzo
  have hpj : 0 < e * (r.posAt t j 0 - cxAt r x y t) :=
    lt_of_lt_of_le hje0 (fl_seg le_rfl hjZ' (R.seg t hmt.le le_rfl))
  -- the point `z`
  have hee := sq_sigma he
  obtain ⟨τ, τ0, τ1, hz0, hz1, -, hzpos, hzle, hzge⟩ := lp_zf he hje (by linarith) hz
  have hdx := pm_dx he z q
  have hdy := fl_dy z q
  have strict : 2 < dist z q → 2 ≤ dist z q ∧ ((z = Z ∧ q = r.posAt t l) ∨ 2 < dist z q) :=
    fun h => ⟨h.le, Or.inr h⟩
  have below : q 1 + 2 < Z 1 → 2 < dist z q := fun h => by
    have : 2 < |z 1 - q 1| := by rw [abs_of_pos (by linarith)]; linarith
    linarith
  by_cases hlx : l = x
  · exact strict (lp_dpiv W ht j l hcj hPF m σ Z R e he hje hpj (Or.inl hlx) z q hz hq')
  by_cases hly : l = y
  · exact strict (lp_dpiv W ht j l hcj hPF m σ Z R e he hje hpj (Or.inr hly) z q hz hq')
  have dodge := lp_ddodge W ht hinv j l hlj hjx hjy hlx hly m σ Z R hZres e he hje hje0 hjZ' z q
    hz hq'
  -- waiting robots
  by_cases hw : colAt r t l ∈ waitingCol
  · rcases lp_dw W ht j l hlj.symm hjx hjy hlx hly m σ Z R e he hje0 hw with h | h
    · refine dodge (Or.inr (Or.inr h)) ?_
      -- the held dodge selection is on the other side (`DodgeHeld`)
      obtain ⟨hc, m', σ', a0, a1, hev', hcm', hσ', hcxm, hnc, htm, ho⟩ := h
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨⟨hDH, -⟩, -⟩, -⟩ := W.win t ht le_rfl
      obtain ⟨g1, g2, g3⟩ := al_since inst r d W.adm l m' hev'.1 hev'.2 t hnc t a1 le_rfl
      have ho' : (gRule σ' ((r.state m').seen l).1 ((r.state m').seen l).2
          (gviewF (r.state m').seen l)).1 = cMv1 := by
        rw [PhaseCertArrExp.gview_seen, PhaseCertArrExp.seen_eq]; exact ho
      obtain ⟨e', he', f1, f2, -⟩ := hDH l _ _ g1 hc ⟨σ', hσ', ho'⟩
      have f3 := f2 j (by rw [hcj]; decide)
      rcases al_eq_or he' he with h | h
      · rw [h] at f3; exact absurd hpj f3
      · rw [h] at f1; linarith
    · rcases h q hq' with h | h
      · exact strict (below h)
      · have : e * (z 0 - q 0) = e * (z 0 - cxAt r x y t) + -e * (q 0 - cxAt r x y t) := by ring
        exact strict (by linarith)
  -- the colours of the upper part
  have hcl : colAt r t l = cMv1 ∨ colAt r t l = cMv2 ∨ (colAt r t l = cMv3 ∨ colAt r t l = cMv4) ∨
      colAt r t l = cVertex ∨ colAt r t l = cEmove := by
    have : ∀ c : Col, c ∈ restFam → c ∉ waitingCol →
        c = cMv1 ∨ c = cMv2 ∨ (c = cMv3 ∨ c = cMv4) ∨ c = cVertex ∨ c = cEmove := by decide
    exact this _ (hRt.1 l hlx hly) hw
  obtain ⟨hEm, -, -, hDE, -⟩ := W.win t ht le_rfl
  have hother : colAt r t l ∈ mvFam → e * (r.posAt t l 0 - cxAt r x y t) ≤ 0 := by
    intro hm
    obtain ⟨e', he', h1, h2, -⟩ := hDE j (by rw [hcj]; decide)
    have := h2 l hlj hm
    rw [pm_sgn_eq he he' hpj h1] at this
    exact not_lt.1 this
  rcases hcl with hc | hc | hc | hc | hc
  · exact dodge (Or.inl hc) (hother (by rw [hc]; decide))
  · exact dodge (Or.inr (Or.inl hc)) (hother (by rw [hc]; decide))
  · have hop := hother (by rcases hc with h | h <;> rw [h] <;> decide)
    obtain ⟨e', he', h3⟩ := lp_out3 W t ht le_rfl l hc
    have hee' : e' = -e := by
      rcases al_eq_or he' he with h | h
      · rw [h] at h3; linarith
      · exact h
    have htg := lp_tgt3 W t ht le_rfl l (Or.inr hc) e' he' (by linarith)
    have hq3 : 3 ≤ e' * (q 0 - cxAt r x y t) := by
      refine fl_seg h3 ?_ hq'
      rcases htg with h | h
      · rw [h]; exact h3
      · exact h
    rw [hee'] at hq3
    have : e * (z 0 - q 0) = e * (z 0 - cxAt r x y t) + -e * (q 0 - cxAt r x y t) := by ring
    exact strict (by linarith)
  · exact strict (lp_dvert W ht j l hlj hcj Z e he hje (by linarith) hpj z q hz hq' hc)
  · exact absurd (hEm l hc) (dg_pf_not hPF)

/-- **Caller obligation, stale-*Compute* clearance** (same rulings; #3999 gap 3, the #3472
clearance argument #3567–#3572): the `AlignPathMv` path of an `align1` *Compute* at `t`, and the
`DodgePath` path of a `move1` robot arriving at `t`, are clear of every other reservation at
`t + 1`; the path was chosen at the selecting *Look* and must be carried across the stale interval. -/
theorem stale_clear (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k)
    (x y : Fin k) (t₀ t : ℕ) (hxy : ({x, y} : Finset (Fin k)) = {a, b}) (ht : t₀ ≤ t)
    (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hinv : ∀ s ≤ t + 1, Inv r s)
    (hent : Entrants r {a, b} (t + 1)) (hno : NoEntryRule r {a, b} t)
    (hX : ExpNoDodge r x y (t + 1)) (hA : ArrInv r x y t₀ (t + 1)) :
    StaleClear r x y t₀ t := by
  have hent' : Entrants r {x, y} (t + 1) := by rw [hxy]; exact hent
  have W : PhaseCertArrLook.AlW inst r d x y t₀ t := by
    refine PhaseCertArrLook.al_mk hadm hH hWin hent' (fun s h0 hs hex => ?_)
      (fun s hs => hinv s (by omega))
    rcases Nat.lt_or_ge t s with h | h
    · obtain rfl : s = t + 1 := by omega
      exact hA.2.2.2.1.2.2.2.2.2.2.2 hex
    · obtain ⟨-, -, -, -, hD, -⟩ := hH s h0 h
      exact hD.2.2.2.2.2.2.2 hex
  exact ⟨stale_al W ht, stale_dg W ht (fun s hs => hinv s (by omega))⟩

open PhaseCertArrLook PhaseCertArrDodge in
/-- **A dodger in the band above `L_p - 2` is in the closed disc of `S(t)`**, and it shows `move2`,
`move3` or `move4`. -/
theorem bs_disc {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (ht : t₀ ≤ t)
    (l : Fin k) (hc : colAt r t l ∈ mvFam) (hb : lpY r x t₀ - 2 ≤ r.posAt t l 1) :
    (colAt r t l = cMv2 ∨ colAt r t l = cMv3 ∨ colAt r t l = cMv4) ∧
    (r.posAt t l 0 - cxAt r x y t) ^ 2 + (r.posAt t l 1 - lpY r x t₀) ^ 2 ≤ radAt r x y t ^ 2 := by
  have hR7 := al_rad W t ht le_rfl
  have hD := (W.arr t ht le_rfl).2.2.2.2.1
  have circ : dist (r.posAt t l) !₂[cxAt r x y t, lpY r x t₀] ≤ radAt r x y t →
      (r.posAt t l 0 - cxAt r x y t) ^ 2 + (r.posAt t l 1 - lpY r x t₀) ^ 2 ≤ radAt r x y t ^ 2 := by
    intro h
    have h2 := pow_le_pow_left₀ dist_nonneg h 2
    rwa [PhaseCertArrExp.hp_dsq] at h2
  have hc' : colAt r t l = cMv1 ∨ colAt r t l = cMv2 ∨ colAt r t l = cMv3 ∨ colAt r t l = cMv4 := by
    simpa only [mvFam, Finset.mem_insert, Finset.mem_singleton] using hc
  rcases hc' with h | h | h | h
  · exfalso
    obtain ⟨e, A, V, -, hAV, ⟨-, h1, -⟩, -⟩ := lp_reg W t ht le_rfl l h
    rcases hAV with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> linarith
  · refine ⟨Or.inl h, ?_⟩
    obtain ⟨m, s', σ, Z, e, R⟩ := mv2_rec W t ht le_rfl l h
    have h1 := R.rec1.h0
    have h2 := R.rec1.hlt
    have h3 := R.hs
    obtain ⟨p1, p2⟩ := R.pst t h3.le le_rfl
    obtain ⟨hcx, hrad⟩ := al_cx r x y p1 p2
    obtain ⟨e', A, V, he', hAV, ⟨g1, g2, g3⟩, -⟩ := lp_reg W s' (by omega) h3.le l R.src
    rw [R.atZ, ← hcx] at g1 g3
    rw [R.atZ] at g2
    rw [← hrad] at hAV
    have hee := PhaseCertPostLookMv.pm_sgn_eq he' R.he g1 R.side
    have hseg := R.seg
    rw [hee] at hseg
    obtain ⟨τ, τ0, τ1, hz0, hz1, -, hpos, hle, -⟩ := lp_zf he' g1
      (by rcases hAV with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> linarith) hseg
    have hsq : (e' * (r.posAt t l 0 - cxAt r x y t)) ^ 2 = (r.posAt t l 0 - cxAt r x y t) ^ 2 := by
      rw [mul_pow]; rcases he' with h | h <;> rw [h] <;> norm_num
    rw [← hsq]
    have hx : e' * (r.posAt t l 0 - cxAt r x y t) ≤ 5 * radAt r x y t / 8 + 5 / 4 := by
      rw [hz0]
      rcases hAV with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hτ : 1 / 2 ≤ τ := by
          by_contra hn
          push Not at hn
          rw [hz1] at hb
          nlinarith [mul_pos (by linarith : 0 < 1 - τ) (by linarith : 0 < lpY r x t₀ - 5 - Z 1)]
        nlinarith [mul_nonneg (sub_nonneg.2 τ1) (sub_nonneg.2 g3.le),
          mul_nonneg (sub_nonneg.2 hτ) (by linarith : 0 ≤ radAt r x y t - 7)]
      · nlinarith [mul_nonneg (sub_nonneg.2 τ1) (sub_nonneg.2 g3.le)]
    have hy2 : (r.posAt t l 1 - lpY r x t₀) ^ 2 ≤ 4 := by nlinarith
    have hx2 := pow_le_pow_left₀ hpos.le hx 2
    nlinarith
  · exact ⟨Or.inr (Or.inl h), circ (hD.2.2.2.2.2.1 l h).2.1.le⟩
  · exact ⟨Or.inr (Or.inr h), circ (hD.2.2.2.2.2.2.1 l h).2.1⟩

open PhaseCertArrLook PhaseCertArrDodge PrefreeGeo in
/-- **A dodger in the band above `L_p - 2` is at least `3 / 2` out on its side.** -/
theorem bs_out {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (ht : t₀ ≤ t)
    (hinv : ∀ s ≤ t, Inv r s) (l : Fin k) (hlx : l ≠ x) (hly : l ≠ y)
    (hc : colAt r t l = cMv2 ∨ colAt r t l = cMv3 ∨ colAt r t l = cMv4)
    (hb : lpY r x t₀ - 2 < r.posAt t l 1) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ 3 / 2 ≤ e * (r.posAt t l 0 - cxAt r x y t) := by
  rcases hc with hc | hc
  · obtain ⟨m, σ, D, hq⟩ := lp_dq W ht l (Or.inr (Or.inl hc))
    obtain ⟨e, he, hpos⟩ := al_side (D.ne W)
    obtain ⟨h1, h2⟩ := hq e he hpos
    have hmem : r.posAt t l ∈ res r t l := left_mem_segment ℝ _ _
    refine ⟨e, he, ?_⟩
    rcases lp_never W hinv m D.h0 D.hlt.le l D.om σ (by rw [D.out]; decide) with h | h
    · rw [D.hcx, al_abs he hpos] at h
      have := h1 _ hmem
      rw [min_eq_right (by linarith)] at this
      linarith
    · have h0 := ((W.arr t₀ le_rfl ht).1.1.2.2.2.2 l hlx hly).2
      rw [h t₀ le_rfl D.h0] at h0
      exact (h2 ⟨t, D.hlt.le, le_rfl, hb⟩ h0 _ hmem).2
  · obtain ⟨e, he, h⟩ := lp_out3 W t ht le_rfl l hc
    exact ⟨e, he, by linarith⟩

open PhaseCertArrLook PhaseCertArrDodge PrefreeGeo in
/-- **The other robots at a `DodgeSel` *Look*** of `j` with a dodger `m` of its side `e` in the
band: low, at least `3 / 2` out on the other side, or on the circle of side `e`. -/
theorem bs_class {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : AlW inst r d x y t₀ t) (ht : t₀ ≤ t)
    (hinv : ∀ s ≤ t, Inv r s) (j m : Fin k) (e : ℝ) (he : e = 1 ∨ e = -1)
    (hlow : ∀ l, r.posAt t l 1 ≤ r.posAt t j 1 ∨ lpY r x t₀ - 2 < r.posAt t l 1)
    (hmc : colAt r t m ∈ mvFam) (hme : 0 < e * (r.posAt t m 0 - cxAt r x y t))
    (l : Fin k) (hlj : l ≠ j) (hlm : l ≠ m) :
    (r.posAt t l 1 ≤ r.posAt t j 1 ∧ 2 ≤ dist (r.posAt t l) (r.posAt t j)) ∨
      e * (r.posAt t l 0 - cxAt r x y t) ≤ -(3 / 2) ∨
      (0 < e * (r.posAt t l 0 - cxAt r x y t) ∧
        (r.posAt t l 0 - cxAt r x y t) ^ 2 + (r.posAt t l 1 - lpY r x t₀) ^ 2 =
          radAt r x y t ^ 2 ∧
        2 ≤ dist (r.posAt t l) (r.posAt t m) ∧
        (r.posAt t l 1 = lpY r x t₀ ∨ lpY r x t₀ + 3 ≤ r.posAt t l 1)) := by
  rcases hlow l with h | hhi
  · exact Or.inl ⟨h, W.sep t le_rfl l j hlj⟩
  right
  have hR7 := al_rad W t ht le_rfl
  have hPF := W.h8 t ht (by omega) ⟨m, PhaseCertPostLookMv.pm_mv_dodge _ hmc⟩
  have hsm := W.sep t le_rfl l m hlm
  have hP := (W.arr t ht le_rfl).2.2.1
  have hRt := (W.arr t ht le_rfl).2.2.2.1
  have hD := (W.arr t ht le_rfl).2.2.2.2.1
  obtain ⟨hEm, -, -, hDE, -, -, -, hVL, -, -, -, -, -, hVH⟩ := W.win t ht le_rfl
  have hee := sq_sigma he
  have sq : (e * (r.posAt t l 0 - cxAt r x y t)) ^ 2 = (r.posAt t l 0 - cxAt r x y t) ^ 2 := by
    linear_combination (r.posAt t l 0 - cxAt r x y t) ^ 2 * hee
  -- a robot of the circle
  have circ : (r.posAt t l 0 - cxAt r x y t) ^ 2 + (r.posAt t l 1 - lpY r x t₀) ^ 2 =
      radAt r x y t ^ 2 → lpY r x t₀ ≤ r.posAt t l 1 →
      r.posAt t l 1 + 1 ≤ lpY r x t₀ + radAt r x y t →
      (r.posAt t l 1 = lpY r x t₀ ∨ lpY r x t₀ + 3 ≤ r.posAt t l 1) →
      e * (r.posAt t l 0 - cxAt r x y t) ≤ -(3 / 2) ∨
      (0 < e * (r.posAt t l 0 - cxAt r x y t) ∧
        (r.posAt t l 0 - cxAt r x y t) ^ 2 + (r.posAt t l 1 - lpY r x t₀) ^ 2 =
          radAt r x y t ^ 2 ∧
        2 ≤ dist (r.posAt t l) (r.posAt t m) ∧
        (r.posAt t l 1 = lpY r x t₀ ∨ lpY r x t₀ + 3 ≤ r.posAt t l 1)) := by
    intro h1 h2 h3 h4
    rcases le_or_gt (e * (r.posAt t l 0 - cxAt r x y t)) 0 with h | h
    · left
      by_contra hn
      push Not at hn
      nlinarith
    · exact Or.inr ⟨h, h1, hsm, h4⟩
  by_cases hp : l = x ∨ l = y
  · have h1 : r.posAt t l 1 = lpY r x t₀ := by
      rcases hp with rfl | rfl
      · exact hP.2.2.1
      · exact hP.2.2.2.1
    refine circ ?_ h1.ge (by linarith) (Or.inl h1)
    rw [h1, eq_piv_R r x y t l hp]; ring
  push Not at hp
  have hcl : ∀ c : Col, c ∈ restFam → (c = cOff ∨ c = cMid) ∨
      (c = cAlign1 ∨ c = cAlign2 ∨ c = cAlign1o) ∨ c ∈ mvFam ∨ c = cVertex ∨ c = cEmove := by
    decide
  rcases hcl _ (hRt.1 l hp.1 hp.2) with h | h | h | h | h
  · exfalso
    rcases hD.1 l h with h | ⟨h, -⟩ <;> linarith
  · exfalso
    have := (hD.2.1 l h).1
    linarith
  · left
    obtain ⟨e', he', h1⟩ := bs_out W ht hinv l hp.1 hp.2 (bs_disc W ht l h hhi.le).1 hhi
    obtain ⟨e₁, he₁, g1, g2, -⟩ := hDE m hmc
    have g3 := g2 l hlm h
    rw [PhaseCertPostLookMv.pm_sgn_eq he he₁ hme g1] at g3
    rcases al_eq_or he' he with h' | h' <;> rw [h'] at h1 <;> linarith
  · have h1 := (hVL l (by rw [h]; decide)).1
    have h2 := (hVH.1 l (by rw [h]; decide)).1
    refine circ ?_ (by linarith) h1 (Or.inr h2)
    have := hRt.2.2.2 hPF.1 hPF.2 l h
    rw [← this, PhaseCertArrExp.hp_dsq]
  · exact absurd (hEm l h) (dg_pf_not hPF)

/-- **Caller obligation, band sight** (PROVED; 03:1x ruling on #3998, `DodgeHeld` (ii); cf. #3603):
at a fresh DodgeSel *Look* the looker sees every dodging robot of its side at height at least
`lpY - 2`.  The run gives the positions (`bs_class`: every other robot is low, on the other side, or
on the circle; `bs_disc`, `bs_out`: the seen dodger), the plane geometry is
`PhaseCertArrStepWinDodge.bs_sees`. -/
theorem band_sight (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k)
    (x y : Fin k) (t₀ t : ℕ) (hxy : ({x, y} : Finset (Fin k)) = {a, b}) (ht : t₀ ≤ t)
    (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hinv : ∀ s ≤ t + 1, Inv r s)
    (hent : Entrants r {a, b} (t + 1)) (hno : NoEntryRule r {a, b} t)
    (hX : ExpNoDodge r x y (t + 1)) (hA : ArrInv r x y t₀ (t + 1)) :
    BandSight r x y t₀ t := by
  have hent' : Entrants r {x, y} (t + 1) := by rw [hxy]; exact hent
  have W : PhaseCertArrLook.AlW inst r d x y t₀ t := by
    refine PhaseCertArrLook.al_mk hadm hH hWin hent' (fun s h0 hs hex => ?_)
      (fun s hs => hinv s (by omega))
    rcases Nat.lt_or_ge t s with h | h
    · obtain rfl : s = t + 1 := by omega
      exact hA.2.2.2.1.2.2.2.2.2.2.2 hex
    · obtain ⟨-, -, -, -, hD, -⟩ := hH s h0 h
      exact hD.2.2.2.2.2.2.2 hex
  have hinv' : ∀ s ≤ t, Inv r s := fun s hs => hinv s (by omega)
  intro j _ _ hom ⟨σ, hσ, hout⟩ m hmj hmc hside hband
  obtain ⟨hT, hsec, hS, -⟩ := lp_dlean W t ht le_rfl j hom σ hσ hout
  have hjR := PhaseCertArrLook.al_dsel W t ht le_rfl j hσ hT hS
  have hlow := PhaseCertArrLook.al_low W t ht le_rfl j hσ hT hsec
  have hR7 := PhaseCertArrLook.al_rad W t ht le_rfl
  have hj5 : r.posAt t j 1 + 5 < lpY r x t₀ := by
    rcases (hH t ht le_rfl).2.2.2.2.1.1 j hom with h | ⟨h, -⟩ <;> linarith
  have hb' : lpY r x t₀ - 2 < r.posAt t m 1 := by
    rcases hlow m with h | h
    · linarith
    · exact h
  have hP := (hH t ht le_rfl).2.2.1
  have hmp : colAt r t m ∉ pivFam := by
    have : ∀ c : Col, c ∈ mvFam → c ∉ pivFam := by decide
    exact this _ hmc
  have hmx : m ≠ x := fun h => hmp (h ▸ hP.1)
  have hmy : m ≠ y := fun h => hmp (h ▸ hP.2.1)
  obtain ⟨hmc', hdisc⟩ := bs_disc W ht m hmc hband
  obtain ⟨e, he, h32⟩ := bs_out W ht hinv' m hmx hmy hmc' hb'
  have hee := sq_sigma he
  have hje : 0 < e * (r.posAt t j 0 - cxAt r x y t) := by
    have h1 : 0 < e * (r.posAt t m 0 - cxAt r x y t) := by linarith
    have h2 : (e * (r.posAt t m 0 - cxAt r x y t)) * (e * (r.posAt t j 0 - cxAt r x y t)) =
        (r.posAt t m 0 - cxAt r x y t) * (r.posAt t j 0 - cxAt r x y t) := by
      linear_combination (r.posAt t m 0 - cxAt r x y t) * (r.posAt t j 0 - cxAt r x y t) * hee
    rw [← h2] at hside
    exact (mul_pos_iff_of_pos_left h1).1 hside
  rw [PrefreeGeo.al_abs he hje] at hjR
  -- the pivot of side `e`
  have hpv : ∃ w, (w = x ∨ w = y) ∧ e * (r.posAt t w 0 - cxAt r x y t) = radAt r x y t := by
    have h1 := eq_piv_R r x y t x (Or.inl rfl)
    have h2 : (e * (r.posAt t x 0 - cxAt r x y t) - radAt r x y t) *
        (e * (r.posAt t x 0 - cxAt r x y t) + radAt r x y t) = 0 := by
      linear_combination h1 + (r.posAt t x 0 - cxAt r x y t) ^ 2 * hee
    rcases mul_eq_zero.1 h2 with h | h
    · exact ⟨x, Or.inl rfl, by linarith⟩
    · refine ⟨y, Or.inr rfl, ?_⟩
      have : r.posAt t y 0 - cxAt r x y t = -(r.posAt t x 0 - cxAt r x y t) := by
        unfold cxAt; ring
      rw [this]; linarith
  obtain ⟨w, hw, hwe⟩ := hpv
  have hw1 : r.posAt t w 1 = lpY r x t₀ := by
    rcases hw with rfl | rfl
    · exact hP.2.2.1
    · exact hP.2.2.2.1
  have hwm : w ≠ m := by rcases hw with rfl | rfl <;> [exact hmx.symm; exact hmy.symm]
  have hws := pc_sep_sq (W.sep t le_rfl w m hwm)
  refine PhaseCertArrStepWinDodge.bs_sees (r.posAt t) j m he hR7 hje hjR hj5 h32 hband hdisc ?_
    (fun l hlj hlm => bs_class W ht hinv' j m e he hlow hmc (by linarith) l hlj hlm)
  rw [← hwe]
  rw [hw1] at hws
  have e1 : (e * (r.posAt t w 0 - cxAt r x y t) - e * (r.posAt t m 0 - cxAt r x y t)) ^ 2 =
      (r.posAt t w 0 - r.posAt t m 0) ^ 2 := by
    linear_combination (r.posAt t w 0 - r.posAt t m 0) ^ 2 * hee
  rw [e1, show (r.posAt t m 1 - lpY r x t₀) ^ 2 = (lpY r x t₀ - r.posAt t m 1) ^ 2 by ring]
  exact hws

/-- **P3, `Win` half** (leaves #3996–#3999): preservation of the window clauses by one step. -/
theorem win_step (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) :
    WinStepObl r a b := by
  intro x y t₀ t hxy ht hH hWin hinv hent hno hX hA
  obtain ⟨hEE, hVL, hVH, hVR⟩ := PhaseCertArrStepWinVert.win_vert k inst hk hinj hfat r d hadm a b
    x y t₀ t hxy ht hH hWin hinv hent hno hX hA
  obtain ⟨hS, hSp⟩ := PhaseCertArrStepWinSight.win_sight k inst hk hinj hfat r d hadm a b
    x y t₀ t hxy ht hH hWin hinv hent hno hX hA
  have hFL := fresh_look_clear k inst hk hinj hfat r d hadm a b x y t₀ t hxy ht hH hWin hinv hent
    hno hX hA
  have hSC := stale_clear k inst hk hinj hfat r d hadm a b x y t₀ t hxy ht hH hWin hinv hent hno hX hA
  have hBS := band_sight k inst hk hinj hfat r d hadm a b x y t₀ t hxy ht hH hWin hinv hent hno hX hA
  have hent' : Entrants r {x, y} (t + 1) := by rw [hxy]; exact hent
  obtain ⟨-, hENF, -, hF⟩ := PrefreeWindow.window_all inst hk hinj hfat r d hadm x y t₀ t ht hH hWin
    hinv hent' (by rw [hxy]; exact hno)
  have hAL := PrefreeWindow.alignLow_next inst r d hadm x y t₀ t ht hH hWin
    (fun s hs => hinv s (by omega)) hent' hA hEE hF
  obtain ⟨hDE, hMS, hDH, hDP, hFS⟩ := PhaseCertArrStepWinDodge.win_dodge k inst hk hinj hfat r d hadm a b
    x y t₀ t hxy ht hH hWin hinv hent hno hX hA hFL hSC hBS hENF hF hAL
  obtain ⟨hOC, hLd, hAH, hAP, hAPM⟩ := PhaseCertArrStepWinOff.win_off k inst hk hinj hfat r d hadm a b
    x y t₀ t hxy ht hH hWin hinv hent hno hX hA hFL hSC
  have hLB := PhaseCertArrStepWinOff.landBox_step inst r d hadm x y t₀ t ht hH hWin hinv hent' hX hA
    (win_landBox (hWin t ht le_rfl))
  have hSH := PhaseCertArrStepWinOff.selHist_step inst r d hadm x y t₀ t ht hH hWin hinv hent' hX hA
    (win_selHist (hWin t ht le_rfl))
  exact win_succ_of inst r d hadm hxy ht hH hWin hno hX hA hEE hS hSp hDE hOC hAH hVL hLd hDH hFS
    hENF hAPM hAP hMS hDP hVR hVH hLB hSH

/-- **P3**: the arranged step. -/
theorem arr_step (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) :
    ArrStepObl r a b :=
  arrStepObl_of (exp_step k inst hk hinj hfat r d hadm a b)
    (arr_inv_step k inst hk hinj hfat r d hadm a b)
    (win_step k inst hk hinj hfat r d hadm a b)

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrStep
