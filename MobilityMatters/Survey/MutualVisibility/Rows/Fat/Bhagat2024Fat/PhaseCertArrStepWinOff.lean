module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertArrExp
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertArrDodge
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertArrRest
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PrefreeWindow

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertArrStepWinOff (piece of #3797)

[Bhagat2024Fat] §3.4 (alignment into a half window: align1 up by 3, align2 horizontal to the half window, landing as off). `win_off` (PROVED): at t+1 `OffClear` (off/mid on the centre line is 8 below L_p), `Landed` (a former aligner is strictly inside the window off the centre line), `AlignHist` (history of every align1/align2/mv1/mv2 robot and every held align1/mv1 snapshot: a selecting Look since t0 with no higher off/mid robot) and `AlignPath` (the horizontal path of an idle align1 robot to ((x_p+cx)/2, y_i) is clear of every other reservation; witness test of #3937). Fifth extension (16 Dec ruling (3), finding of #3999): also `AlignPathMv` at t+1 (a MOVING align1 robot: the horizontal path from its pending target y to ((x_p+cx)/2, y_1) is clear of every other reservation; proved at the selecting Look that outputs align1, then kept), and `AlignPathMv` at t is in hWin, so the arrival step of an align1 robot gives `AlignPath` directly. Use AlignHist/Landed/OffClear/AlignPath at t, `al_held`-style snapshot reasoning (`snap_prefix`), `select_quiet`, `select_not_align`, al_sel facts.

Restub of 16 Dec (03:1x ruling on #3998, 01:30 ruling on #3999; witnesses W3998, W3999b): the path conclusions stay mandatory, and the leaf receives explicit step premises, owed by the caller `PhaseCertArrStep` (`fresh_look_clear`, `stale_clear`): `FreshLookClear r x y t₀ t` (the new reservation of a robot making an idle *Look* at `t` is clear of every held `AlignPath`/`AlignPathMv`/`DodgePath` path at `t + 1`) and `StaleClear r x y t₀ t` (the `AlignPathMv` path of an `align1` *Compute* at `t` and the `DodgePath` path of a `move1` arrival at `t` are clear at `t + 1`). Path clearance must not be derived from endpoint clearance; the other reservations shrink (`si_res_step`) unless their robot makes an idle *Look*.

Restub of 16 Dec (coordinator ruling on witness W3999c, `ownscratch/lane3/witness_3999c.lean`): the statement text is unchanged, `OffClear` (core) is split. *Before an expansion* (neither pivot in `expFam`): off/mid on the line `x = cxAt` is more than 8 below `L_p`. *During an expansion*: for every anchor `ExpAnchor r x y t₀ t c R e` (the pivot clause of `ExpPart` with the original centre `c` and radius `R`), off/mid on the line `x = c` is more than 8 below `L_p`, and a landed robot (another colour since `t₀`) satisfies `0 < |x - c| < R`. W3999c (cxAt moves to `cx0 + e R0 / 2` at the first `expand moving` arrival) no longer refutes `OffClear (t + 1)`. Steps of the proof (done, `wo_offland`): the entry step (both pivots at `R`, `cxAt = c`, `radAt = R`: from the pre-expansion case and `Landed` at `t`); the steps during the expansion (the anchor is unique: show any anchor at `t + 1` is an anchor at `t` with the same `c, R`; no aligner exists, `ExpNoDodge`, so no robot lands); the exit (both pivots at `2R`, `cxAt = c`: the pre-expansion case from `x = c → …`, and `Landed (t + 1)` from `|x - c| < R < 2R`). Audit: the only other consumer, `PhaseCertArrDodge` (`dg_hist`), reads the pre-expansion case under `DgPF` (`dg_pf_not`).

Restub of 18 Dec (W3721Z2, #3721): the statement text is unchanged. `ArrangedInv`/core interfaces as of 18 Dec (W3721Z2 rulings): `DodgeLow` box 2 is `8|z-cx| ≤ 5 rad + 10` (within `5rad/8 + 5/4`); `DodgePart` (1) aligned disjunct is `8|x-cx| ≤ 5 rad`; `DodgePart` (3) (align2 target and idle position) is `2|·-cx| ≤ rad` and `rad ≤ 8|·-cx| ≤ 5 rad`; the last `ExpPart` clause is `4|x-c0| ≤ 5 R0`, with `2|x-c0| ≤ R0` for robots off/mid on all of `[t₀, t]`; `AlignHist` carries SelHigh (at the selecting *Look* `s₀` of every align1/align2/align1o robot and of every held off/mid snapshot outputting align1/align1o, the robot is more than `8` below every pivot of `t₀`, and a held snapshot's robot has not moved since `s₀`). New here: the successor of SelHigh, from `fresh_align_outside` (`ownscratch/lane5/x3721i/FreshSel.lean`) in three cases: no pivot in `expFam` (OffClear pre-half, DodgePart (1)); exit window (`exit_geom`, `ownscratch/lane8/x3721c/ExitGeom.lean`: `cxAt = c`, `radAt = 2R`, last ExpPart clause); live expansion (ExpNoFree puts the pivots at the anchor). The two-sided DodgePart (3) gives `Landed`'s `0 < |x - cx|` at an align2 landing (answers W3999dA). W3999dB (`ownscratch/lane2/witness_3999d.lean`, a `pemove` target equal to the own position makes a second anchor) is resolved, see the last paragraph of this header; direction of the ruling: no vertex during an expansion from `Aux` X4 and `ExpSight` (B) at the pemove *Look* (`PhaseCertArrStepWinSight.ws_aux` / `PhaseCertArrStepWinVert.wv_aux`).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.4–3.5 | `win_off` | PROVED |
| #3721 (L) of `PrefixHist`: anchored landing box at every height, creation and step (a clause of `Win`; its step is used in `win_step`) | `LandBox`, `landBox_init`, `landBox_step`, `landBox_lt_rad` | PROVED |
| #3721 (P) of `PrefixHist` (18 Dec ruling): persistent landed selector history (executed and pending selection levels), creation, preservation by every event (fresh *Look*s while other selections are pending included), band exclusion for #3987 (b3) (`SelHist` is a clause of `Win`; its step is used in `win_step`) | `SelExec`, `SelRecE`, `SelPend`, `SelLev`, `SelHist`, `selHist_init`, `selHist_step`, `selHist_band`, `sh_low` | PROVED |
| (auxiliary) | `wo_anchor_unique` (one anchor per time), `wo_offland` (OffClear, Landed: pre-expansion, entry, keep via `exp_keep`, exit), `wo_hist` (AlignHist with SelHigh), `wo_path` (AlignPath, AlignPathMv), `wo_fresh`, `wo_fresh_out` | PROVED |

Imports: `PhaseCertArrExp` (`Aux`, `aux_step`, `exp_keep`) and `PhaseCertArrDodge` (rule lemmas, `DgW`) directly; `PhaseCertArrStepWinVert` would put the closure at 63 (> 60), so its `wv_aux` induction is repeated here as `wo_ctx`. W3999dB is excluded because `exp_keep` keeps the `Aux` witnesses through the expansion and the anchor is unique (`wo_anchor_unique`).
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrStepWinOff

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-! ## Anchor uniqueness -/

/-- The reference abscissa of a pivot: the pending target of a moving `pemove`, else the position. -/
noncomputable def wo_refK {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (p : Fin k) : ℝ :=
  if colAt r t p = cPemove then
    (match (r.state t).phase p with
      | .moving y => (show P from y) 0
      | _ => r.posAt t p 0)
  else r.posAt t p 0

/-- The multiple of the radius at which the reference abscissa lies. -/
noncomputable def wo_kap {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (p q : Fin k) : ℝ :=
  if colAt r t p = cPemove ∨ colAt r t p = cExpanded then 2
  else if colAt r t p = cExpansion then 1
  else if colAt r t q = cExpansion then 1 else 2

/-- The radius multiple `wo_kap r t p q` is always at least `1`: `wo_kap` only ever returns `1` or `2`, according to the colours of `p` and `q` at `t`. -/
theorem wo_kap_pos {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (p q : Fin k) : 1 ≤ wo_kap r t p q := by
  unfold wo_kap; split_ifs <;> norm_num

/-- Every anchor puts the reference abscissa of a pivot at `wo_kap · R` on its side. -/
theorem wo_anchor_ref {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {a b : Fin k} {t₀ t : ℕ} {c R e : ℝ} (h : ExpAnchor r a b t₀ t c R e) (p q : Fin k) (ep : ℝ)
    (hsel : (p = a ∧ q = b ∧ ep = e) ∨ (p = b ∧ q = a ∧ ep = -e))
    (hp : colAt r t p ∈ pivFam) : ep * (wo_refK r t p - c) = wo_kap r t p q * R := by
  obtain ⟨-, he, hall⟩ := h
  have hep : ep * ep = 1 := by
    rcases hsel with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> rcases he with rfl | rfl <;> norm_num
  obtain ⟨-, -, hEx, hPe, hEd, hPF⟩ := hall p q ep hsel
  have hcases : colAt r t p = cPivot ∨ (colAt r t p = cPrefree ∨ colAt r t p = cFree) ∨ colAt r t p = cExpansion ∨
      colAt r t p = cPemove ∨ colAt r t p = cExpanded := by
    have : ∀ c : Col, c ∈ pivFam → c = cPivot ∨ (c = cPrefree ∨ c = cFree) ∨ c = cExpansion ∨ c = cPemove ∨
        c = cExpanded := by decide
    exact this _ hp
  rcases hcases with hc | hc | hc | hc | hc
  · have hk : wo_refK r t p = r.posAt t p 0 := by
      unfold wo_refK; rw [ite_eq_right (by rw [hc]; decide)]
    rw [hk]
    rcases hPF (Or.inl hc) with ⟨h1, hq⟩ | ⟨h2, hq⟩
    · have : wo_kap r t p q = 1 := by
        unfold wo_kap; rw [ite_eq_right (by rw [hc]; decide), ite_eq_right (by rw [hc]; decide), ite_eq_left hq]
      rw [this, h1, one_mul]
    · have : wo_kap r t p q = 2 := by
        unfold wo_kap; rw [ite_eq_right (by rw [hc]; decide), ite_eq_right (by rw [hc]; decide),
          ite_eq_right (by rw [hq]; decide)]
      rw [this, h2]
  · have hk : wo_refK r t p = r.posAt t p 0 := by
      unfold wo_refK; rw [ite_eq_right (by rcases hc with hc | hc <;> rw [hc] <;> decide)]
    rw [hk]
    rcases hPF (Or.inr hc) with ⟨h1, hq⟩ | ⟨h2, hq⟩
    · have : wo_kap r t p q = 1 := by
        unfold wo_kap; rw [ite_eq_right (by rcases hc with hc | hc <;> rw [hc] <;> decide), ite_eq_right (by rcases hc with hc | hc <;> rw [hc] <;> decide), ite_eq_left hq]
      rw [this, h1, one_mul]
    · have : wo_kap r t p q = 2 := by
        unfold wo_kap; rw [ite_eq_right (by rcases hc with hc | hc <;> rw [hc] <;> decide), ite_eq_right (by rcases hc with hc | hc <;> rw [hc] <;> decide),
          ite_eq_right (by rw [hq]; decide)]
      rw [this, h2]
  · have hk : wo_refK r t p = r.posAt t p 0 := by
      unfold wo_refK; rw [ite_eq_right (by rw [hc]; decide)]
    have : wo_kap r t p q = 1 := by
      unfold wo_kap; rw [ite_eq_right (by rw [hc]; decide), ite_eq_left hc]
    rw [hk, this, (hEx hc).1, one_mul]
  · have : wo_kap r t p q = 2 := by unfold wo_kap; rw [ite_eq_left (Or.inl hc)]
    rw [this]
    obtain ⟨hmv, hst⟩ := hPe hc
    unfold wo_refK; rw [ite_eq_left hc]
    rcases hph : (r.state t).phase p with _ | ⟨a', cf⟩ | y
    · exact hst (fun y h' => by rw [hph] at h'; cases h')
    · exact hst (fun y h' => by rw [hph] at h'; cases h')
    · have hy := hmv y hph
      have : (show P from y) 0 = c + ep * (2 * R) := by
        subst hy; simp
      show ep * ((show P from y) 0 - c) = 2 * R
      rw [this]
      have : ep * (c + ep * (2 * R) - c) = (ep * ep) * (2 * R) := by ring
      rw [this, hep, one_mul]
  · have hk : wo_refK r t p = r.posAt t p 0 := by
      unfold wo_refK; rw [ite_eq_right (by rw [hc]; decide)]
    have : wo_kap r t p q = 2 := by unfold wo_kap; rw [ite_eq_left (Or.inr hc)]
    rw [hk, this, hEd hc]

/-- **The anchor is unique** at each time (both pivots show a pivot colour). -/
theorem wo_anchor_unique {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {a b : Fin k} {t₀ t : ℕ} {c R e c' R' e' : ℝ} (h : ExpAnchor r a b t₀ t c R e)
    (h' : ExpAnchor r a b t₀ t c' R' e') (ha : colAt r t a ∈ pivFam)
    (hb : colAt r t b ∈ pivFam) : c = c' ∧ R = R' ∧ e = e' := by
  have hA := wo_anchor_ref h a b e (Or.inl ⟨rfl, rfl, rfl⟩) ha
  have hB := wo_anchor_ref h b a (-e) (Or.inr ⟨rfl, rfl, rfl⟩) hb
  have hA' := wo_anchor_ref h' a b e' (Or.inl ⟨rfl, rfl, rfl⟩) ha
  have hB' := wo_anchor_ref h' b a (-e') (Or.inr ⟨rfl, rfl, rfl⟩) hb
  have k1 := wo_kap_pos r t a b
  have k2 := wo_kap_pos r t b a
  have hR : 7 ≤ R := h.1
  have hR' : 7 ≤ R' := h'.1
  have hS : e * (wo_refK r t a - wo_refK r t b) = (wo_kap r t a b + wo_kap r t b a) * R := by
    linear_combination hA + hB
  have hS' : e' * (wo_refK r t a - wo_refK r t b) = (wo_kap r t a b + wo_kap r t b a) * R' := by
    linear_combination hA' + hB'
  have hp1 : 0 < (wo_kap r t a b + wo_kap r t b a) * R := by positivity
  have hp2 : 0 < (wo_kap r t a b + wo_kap r t b a) * R' := by positivity
  have hee : e = e' := by
    rcases h.2.1 with rfl | rfl <;> rcases h'.2.1 with rfl | rfl
    · rfl
    · nlinarith
    · nlinarith
    · rfl
  subst hee
  have hRR : R = R' := by
    have : (wo_kap r t a b + wo_kap r t b a) * R = (wo_kap r t a b + wo_kap r t b a) * R' := by
      rw [← hS, ← hS']
    have hk : wo_kap r t a b + wo_kap r t b a ≠ 0 := by linarith
    exact mul_left_cancel₀ hk this
  subst hRR
  refine ⟨?_, rfl, rfl⟩
  rcases h.2.1 with rfl | rfl <;> linarith


open PhaseCertArrDodge in
/-- A fresh `align1`/`align1o` selector is a highest robot below the line, one pivot shows `free`,
and its target side is free. (It may stand inside a full half window, dev. xiii.) -/
theorem wo_fresh_out (p : P) (c : Col) (O : Finset (P × Col)) (hp : (p, c) ∈ O)
    (hc : c = cOff ∨ c = cMid)
    (h : (bRule p c O).1 = cAlign1 ∨ (bRule p c O).1 = cAlign1o) :
    TwoPiv O ∧ p 1 < pY O ∧ p 1 = secY O ∧ (PivCol O 1 cFree ∨ PivCol O (-1) cFree) ∧
      FreeS O (alignSide p O) := by
  have hd : (bRule p c O).1 ∈ ArrangedInv.dodgeFam := by
    rcases h with h | h <;> rw [h] <;> decide
  obtain ⟨hT, hlow, hsec, hsel⟩ := dg_off p c O hc hd
  rcases hsel with ⟨-, hb⟩ | ⟨hA, hF, -⟩
  · exfalso; rw [hb] at h
    rcases h with h | h
    · exact absurd (show cMv1 = cAlign1 from h) (by decide)
    · exact absurd (show cMv1 = cAlign1o from h) (by decide)
  exact ⟨hT, hlow, hsec, hA.2.1, hF⟩


/-! ## One step of one robot -/

/-- A *Compute* discharges a held snapshot: if `j` is in phase `.looked a cf` at `t` and the event at `t` is `.compute j`, then `j` is in no `.looked a' cf'` phase at `t + 1`. -/
theorem wo_comp_moving {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (t : ℕ) (j : Fin k) (a : PlaneAdv k) (cf : Fin k → P × Col)
    (hph : (r.state t).phase j = .looked a cf) (hev : r.ev t = .compute j) :
    ∀ a' cf', (r.state (t + 1)).phase j ≠ .looked a' cf' := by
  intro a' cf' h
  change ((r.state t).run _ _ (r.adv t) (r.ev t)).phase j = _ at h
  rw [hev] at h
  simp only [Assemble.PlaneEvents.EState.run, hph, Function.update_self] at h
  all_goals cases h

open PhaseCertArrExp in
/-- The colour after one step: unchanged, or the rule output of a *Compute*. -/
theorem wo_col {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (j : Fin k) :
    colAt r (t + 1) j = colAt r t j ∨
    ∃ (a : PlaneAdv k) (cf : Fin k → P × Col) (σ : ℝ), r.ev t = .compute j ∧
      (r.state t).phase j = .looked a cf ∧ (σ = 1 ∨ σ = -1) ∧ (cf j).1 = r.posAt t j ∧
      (cf j).2 = colAt r t j ∧ r.posAt (t + 1) j = r.posAt t j ∧
      colAt r (t + 1) j = (bRule (flipX σ (cf j).1) (cf j).2 (flipO σ (gviewF cf j))).1 ∧
      colAt r (t + 1) j = (gRule σ (cf j).1 (cf j).2 (gviewF cf j)).1 := by
  rcases rstep inst r d hadm t j with ⟨-, hcc, -⟩ | ⟨-, -, -, hcc, -⟩ |
      ⟨hev, a, cf, hph, hp, hcf, hcl, σ, hσ, hcn, -, -⟩ | ⟨y, q, -, -, -, hcc, -⟩ |
      ⟨y, -, -, -, hcc, -⟩
  · exact Or.inl hcc
  · exact Or.inl hcc
  · exact Or.inr ⟨a, cf, σ, hev, hph, hσ, hcf, hcl, hp, by rw [hcn, gRule_eq], hcn⟩
  · exact Or.inl hcc
  · exact Or.inl hcc

open PhaseCertArrExp PhaseCertArrDodge in
/-- An `off`/`mid` robot at `t + 1` was `off`/`mid` at `t`, or an `align2` robot landing by its
*Compute*; it did not move. -/
theorem wo_om_prev {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (l : Fin k)
    (h : colAt r (t + 1) l = cOff ∨ colAt r (t + 1) l = cMid) :
    r.posAt (t + 1) l = r.posAt t l ∧ ((colAt r t l = cOff ∨ colAt r t l = cMid) ∨
      (colAt r t l = cAlign2 ∧ ∀ y : P, (r.state t).phase l ≠ .moving y)) := by
  rcases wo_col inst r d hadm t l with hcc | ⟨a, cf, σ, -, hph, -, -, hcl, hp, hcn, -⟩
  · have hc : colAt r t l = cOff ∨ colAt r t l = cMid := hcc ▸ h
    exact ⟨stay_pos inst r d hadm t l (by rcases hc with e | e <;> rw [e] <;> decide), Or.inl hc⟩
  · refine ⟨hp, ?_⟩
    have hm : (bRule (flipX σ (cf l).1) (cf l).2 (flipO σ (gviewF cf l))).1 ∈
        ({cOff, cMid} : Finset Col) := by
      rw [← hcn]; rcases h with e | e <;> rw [e] <;> decide
    rcases dg_off_src _ _ _ hm with e | e | e <;> rw [hcl] at e
    · exact Or.inl (Or.inl e)
    · exact Or.inl (Or.inr e)
    · exact Or.inr ⟨e, fun y hy => by rw [hph] at hy; cases hy⟩

/-- The reservation of a robot that does not make an idle *Look* shrinks: a clause on it at `t`
holds at `t + 1`. -/
theorem wo_tr {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (l : Fin k) (hnl : ¬ (r.ev t = .look l ∧ (r.state t).phase l = .idle)) (z Z : P)
    (h : ∀ q ∈ res r t l, 2 ≤ dist z q ∧ ((z = Z ∧ q = r.posAt t l) ∨ 2 < dist z q)) :
    ∀ q ∈ res r (t + 1) l, 2 ≤ dist z q ∧ ((z = Z ∧ q = r.posAt (t + 1) l) ∨ 2 < dist z q) := by
  obtain ⟨hsub, hpos⟩ := si_res_step r t l hnl
  intro q hq
  obtain ⟨h1, h2⟩ := h q (hsub hq)
  refine ⟨h1, ?_⟩
  rcases h2 with ⟨hz, hql⟩ | h2
  · left
    refine ⟨hz, ?_⟩
    rw [hql] at hq ⊢
    exact (hpos hq).symm
  · exact Or.inr h2

open PhaseCertArrDodge in
/-- The window at `t` (as `PhaseCertArrStepWinVert.wv_W`). -/
theorem wo_W {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} (hadm : RunAdmitted bhagatProg inst r d) {x y : Fin k} {t₀ t : ℕ}
    (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hent : Entrants r {x, y} (t + 1))
    (hX : ExpNoDodge r x y (t + 1)) (hA : ArrInv r x y t₀ (t + 1)) :
    DgW inst r d x y t₀ t := by
  refine ⟨hadm, hH, hWin, hent, fun s h0 hs hex => ?_⟩
  rcases Nat.lt_or_eq_of_le hs with h | rfl
  · obtain ⟨-, -, -, -, hD, -⟩ := hH s h0 (by omega)
    exact hD.2.2.2.2.2.2.2 hex
  · obtain ⟨l, hl⟩ := hex
    exact dg_pf_of hA.2.1 fun hx => (hX hx l).1 hl

open PhaseCertArrExp in
/-- The auxiliary expansion invariant on `[t₀, t]` and the step context at `t` (the induction of
`PhaseCertArrExp.arr_exp`). -/
theorem wo_ctx {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ)
    (ht : t₀ ≤ t) (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hinv : ∀ s ≤ t + 1, Inv r s)
    (hent : Entrants r {x, y} (t + 1)) (hA : ArrInv r x y t₀ (t + 1)) :
    StepCtx r x y t₀ t := by
  have hHyp : ∀ u, t₀ ≤ u → u ≤ t → HypAt r x y t₀ u := fun u h1 h2 =>
    ⟨hH u h1 h2, hWin u h1 h2, hinv u (by omega)⟩
  have hAll : ∀ u, t₀ ≤ u → u ≤ t → ∀ v, t₀ ≤ v → v ≤ u → Aux r x y t₀ v := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base =>
      intro _ v h1 h2
      rw [show v = t₀ by omega]
      exact aux_init inst r d hadm x y t₀ (hH t₀ le_rfl ht).1
    | succ u hu ih =>
      intro hut v h1 h2
      rcases Nat.lt_or_eq_of_le h2 with h | rfl
      · exact ih (by omega) v h1 (by omega)
      · obtain ⟨-, -, hP, hR, hD, -⟩ := hH (u + 1) (by omega) hut
        exact aux_step inst r d hadm x y t₀ u ⟨hu, fun w h1 h2 => hHyp w h1 (by omega),
          ⟨hP, hR, hD, hinv (u + 1) (by omega)⟩, fun s hs => hent s (by omega), ih (by omega)⟩
  obtain ⟨-, hP, hR, hD, -⟩ := hA
  exact ⟨ht, hHyp, ⟨hP, hR, hD, hinv (t + 1) le_rfl⟩, hent,
    fun u h1 h2 => hAll u h1 h2 u h1 le_rfl⟩

/-- The centre and radius of `{x, y}` are the midpoint and half the absolute difference of the first coordinates of `p` and `q`, whichever of the two orders `h` gives for the pair `{x, y}`. -/
theorem wo_cxrad {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    {x y p q : Fin k} (h : (p = x ∧ q = y) ∨ (p = y ∧ q = x)) (s : ℕ) :
    cxAt r x y s = (r.posAt s p 0 + r.posAt s q 0) / 2 ∧
      radAt r x y s = |r.posAt s p 0 - r.posAt s q 0| / 2 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · refine ⟨by unfold cxAt; ring, by unfold radAt; rw [abs_sub_comm]⟩

open PhaseCertArrExp in
/-- **A waiting pivot during an expansion** (`pivot`/`free`): the centre line is the anchor's and
the radius is `R` (the other pivot shows `expansion`) or `2R` (it shows `expanded`). -/
theorem wo_geom {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {x y : Fin k} {t₀ s : ℕ} {c R e : ℝ} (hB : ExpBody r x y t₀ s c R e) (q p : Fin k)
    (hqp : (q = x ∧ p = y) ∨ (q = y ∧ p = x))
    (hq : colAt r s q = cPivot ∨ colAt r s q = cPrefree ∨ colAt r s q = cFree) :
    cxAt r x y s = c ∧ ((radAt r x y s = R ∧ colAt r s p = cExpansion) ∨
      (radAt r x y s = 2 * R ∧ colAt r s p = cExpanded)) := by
  obtain ⟨hR, he, hpv, -⟩ := hB
  obtain ⟨ep, sel⟩ : ∃ ep : ℝ, (q = x ∧ p = y ∧ ep = e) ∨ (q = y ∧ p = x ∧ ep = -e) := by
    rcases hqp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨e, Or.inl ⟨h1, h2, rfl⟩⟩
    · exact ⟨-e, Or.inr ⟨h1, h2, rfl⟩⟩
  have hep := sel_ep he sel
  obtain ⟨-, -, -, -, -, hPF⟩ := hpv q p ep sel
  obtain ⟨-, -, hEx, -, hEd, -⟩ := hpv p q (-ep) (sel_swap sel)
  obtain ⟨hc, hr⟩ := wo_cxrad r (sel_pair sel) s
  rcases hPF hq with ⟨h1, hp⟩ | ⟨h1, hp⟩
  · have h2 := (hEx hp).1
    refine ⟨?_, Or.inl ⟨?_, hp⟩⟩
    · rw [hc]; rcases hep with rfl | rfl <;> linarith
    · rw [hr]
      have : r.posAt s q 0 - r.posAt s p 0 = ep * (2 * R) := by
        rcases hep with rfl | rfl <;> linarith
      rw [this, abs_mul, abs_of_pos (by linarith : (0:ℝ) < 2 * R)]
      rcases hep with rfl | rfl <;> norm_num
  · have h2 := hEd hp
    refine ⟨?_, Or.inr ⟨?_, hp⟩⟩
    · rw [hc]; rcases hep with rfl | rfl <;> linarith
    · rw [hr]
      have : r.posAt s q 0 - r.posAt s p 0 = ep * (4 * R) := by
        rcases hep with rfl | rfl <;> linarith
      rw [this, abs_mul, abs_of_pos (by linarith : (0:ℝ) < 4 * R)]
      rcases hep with rfl | rfl <;> norm_num <;> ring

/-- A pivot of the weak cut is on `L_p`. -/
theorem wo_piv0 {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {x y : Fin k} {t₀ : ℕ} (hw : ReadyW r x y t₀) (l : Fin k) (hl : colAt r t₀ l = cPivot) :
    r.posAt t₀ l 1 = lpY r x t₀ := by
  obtain ⟨⟨-, -, -, hyy, hr⟩, -⟩ := hw
  by_cases hx : l = x
  · rw [hx]; rfl
  by_cases hy : l = y
  · rw [hy]; exact hyy.symm
  · rcases (hr l hx hy).1 with e | e <;> rw [e] at hl <;> exact absurd hl (by decide)

/-- Multiplying both arguments by the sign `σ`, with `hσ : σ = 1 ∨ σ = -1`, does not change the absolute difference: `|σ * u - σ * v| = |u - v|`. -/
theorem wo_abs_sig {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (u v : ℝ) : |σ * u - σ * v| = |u - v| := by
  rw [← mul_sub, abs_mul]; rcases hσ with rfl | rfl <;> norm_num

open PhaseCertArrExp PhaseCertArrDodge in
/-- **A fresh selecting *Look*** of an `off`/`mid` robot (`align1`, `move1`, `align1o`): the robot
is a highest `off`/`mid` robot, and for an `align1`/`align1o` output outside an expansion it is more
than `8` below `L_p` (`PrefreeStep.sel_never`: it never left `off`/`mid` since the cut, so it still
stands at its position of the cut). -/
theorem wo_fresh {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : DgW inst r d x y t₀ t) (ht : t₀ ≤ t)
    (hinv : ∀ s ≤ t, Inv r s) (j : Fin k) (hom : colAt r t j = cOff ∨ colAt r t j = cMid) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hout : (gRule σ (r.posAt t j) (colAt r t j) (viewAt r t j)).1 ∈
      ({cAlign1, cMv1, cAlign1o} : Finset Col)) :
    (∀ l, (colAt r t l = cOff ∨ colAt r t l = cMid) → r.posAt t l 1 ≤ r.posAt t j 1) ∧
    ((gRule σ (r.posAt t j) (colAt r t j) (viewAt r t j)).1 ∈
        ({cAlign1, cAlign1o} : Finset Col) →
      ¬ (colAt r t x ∈ expFam ∨ colAt r t y ∈ expFam) → r.posAt t j 1 + 8 < lpY r x t₀) := by
  have hb : (gRule σ (r.posAt t j) (colAt r t j) (viewAt r t j)).1 =
      (bRule (flipX σ (r.posAt t j)) (colAt r t j) (flipO σ (viewAt r t j))).1 := by
    rw [gRule_eq]
  have hd : (bRule (flipX σ (r.posAt t j)) (colAt r t j) (flipO σ (viewAt r t j))).1 ∈
      dodgeFam := by
    rw [← hb]
    have key : ∀ c : Col, c ∈ ({cAlign1, cMv1, cAlign1o} : Finset Col) → c ∈ dodgeFam := by
      decide
    exact key _ hout
  obtain ⟨hT, -, hsec, -⟩ := dg_off _ _ _ hom hd
  obtain ⟨hpY, hcx, hrad⟩ := dg_view W t ht le_rfl j hσ hT
  have hD := (W.arr t ht le_rfl).2.2.2.2.1
  refine ⟨fun l hl => ?_, fun hA hnE => ?_⟩
  · by_contra hlt
    push Not at hlt
    have hlj : l ≠ j := by rintro rfl; exact lt_irrefl _ hlt
    obtain ⟨f, hfj, hf1, hf2, -, hsee⟩ :=
      sees_up_of_above (r.posAt t) (sep_of_inv r t (hinv t le_rfl)) j l hlj hlt
    have hmem : (flipX σ (r.posAt t f), colAt r t f) ∈ flipO σ (viewAt r t j) :=
      flipO_mem_view r t j f σ (Or.inr ⟨hfj, hsee⟩)
    have hl5 : r.posAt t l 1 + 5 < lpY r x t₀ := by
      rcases hD.1 l hl with h | ⟨h, -⟩ <;> linarith
    have hlow : (flipX σ (r.posAt t f), colAt r t f) ∈ lowS (flipO σ (viewAt r t j)) := by
      refine Finset.mem_filter.2 ⟨hmem, ?_⟩
      show flipX σ (r.posAt t f) 1 < pY (flipO σ (viewAt r t j))
      rw [flip_apply1, hpY]; linarith
    have hne : (lowS (flipO σ (viewAt r t j))).Nonempty := ⟨_, hlow⟩
    have hle : flipX σ (r.posAt t f) 1 ≤ secY (flipO σ (viewAt r t j)) := by
      unfold secY; rw [dite_eq_left hne]
      exact Finset.le_sup' (fun x : P × Col => x.1 1) hlow
    rw [← hsec, flip_apply1, flip_apply1] at hle
    linarith
  · have hal : (bRule (flipX σ (r.posAt t j)) (colAt r t j) (flipO σ (viewAt r t j))).1 = cAlign1 ∨
        (bRule (flipX σ (r.posAt t j)) (colAt r t j) (flipO σ (viewAt r t j))).1 = cAlign1o := by
      rw [← hb]
      rcases Finset.mem_insert.1 hA with h | h
      · exact Or.inl h
      · exact Or.inr (Finset.mem_singleton.1 h)
    have hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y := by
      intro l hl
      by_contra hn
      exact W.ent t (by omega) l (by simpa using hn) (Finset.mem_union_right _ hl)
    obtain ⟨hI, hF, -, -, hNB⟩ := PrefreeWindow.al_window_inv inst r d W.adm x y t₀ t W.arr
      W.win hinv (fun u hu => W.ent u (by omega)) t ht le_rfl
    obtain ⟨⟨q, hq, -⟩, -⟩ := id hI
    have hA0 := W.arr t ht le_rfl
    obtain ⟨e, Se⟩ := PrefreeWindow.selF hA0 (W.win t ht le_rfl) (hinv t le_rfl) hE hF hI hNB j hom _ _
      ⟨σ, hσ, rfl, rfl⟩ (by rw [hb]; exact hal)
    have hN := PrefreeStep.sel_never ht hA0 hom (fun h => (hq j h).2) Se
    obtain ⟨-, -, -, -, -, -, -, -, hOS, -⟩ := W.win t ht le_rfl
    obtain ⟨-, hx0, hy0, -, hlow0⟩ := hA0.1.1
    have h0 := hN t₀ le_rfl ht
    have hjx : j ≠ x := by
      rintro rfl; rw [hx0] at h0; exact absurd h0 (by decide)
    have hjy : j ≠ y := by
      rintro rfl; rw [hy0] at h0; exact absurd h0 (by decide)
    rw [hOS j hN]
    exact (hlow0 j hjx hjy).2

open PhaseCertArrExp PhaseCertArrDodge in
/-- **`AlignHist` at the successor**. -/
theorem wo_hist {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ)
    (ht : t₀ ≤ t) (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hinv : ∀ s ≤ t + 1, Inv r s)
    (hent : Entrants r {x, y} (t + 1)) (hX : ExpNoDodge r x y (t + 1))
    (hA : ArrInv r x y t₀ (t + 1)) : AlignHist r t₀ (t + 1) := by
  have W := wo_W (d := d) hadm hH hWin hent hX hA
  obtain ⟨-, -, -, -, -, hAH, -⟩ := hWin t ht le_rfl
  have hSD : ∀ c : Col, c ∈ ({cAlign1, cAlign2, cMv1, cMv2, cAlign1o} : Finset Col) →
      c ∈ dodgeFam := by decide
  refine ⟨fun j hj => ?_, fun j a' cf hph hom hex => ?_⟩
  · by_cases hS : colAt r t j ∈ ({cAlign1, cAlign2, cMv1, cMv2, cAlign1o} : Finset Col)
    · obtain ⟨s₀, h1, h2, hev, hid, hom, hnv, hhi, hsel⟩ := hAH.1 j hS
      refine ⟨s₀, h1, by omega, hev, hid, hom, fun v hv1 hv2 hlv hiv => ?_, hhi,
        fun hA' => hsel ?_⟩
      · rcases Nat.lt_or_ge v t with hvt | hvt
        · exact hnv v hv1 hvt hlv hiv
        · rw [show v = t by omega]
          rintro (e | e) <;> rw [e] at hS <;> exact absurd hS (by decide)
      · -- the colour at `t` is an aligning colour: `move1`/`move2` never output one
        by_contra hnA
        have hmv : colAt r t j = cMv1 ∨ colAt r t j = cMv2 := by
          revert hS hnA; generalize colAt r t j = c; revert c; decide
        rcases wo_col inst r d hadm t j with hcc | ⟨a, cf, σ, -, -, -, -, hcl, -, hcn, -⟩
        · rw [hcc] at hA'; exact hnA hA'
        · rw [hcl] at hcn
          rcases hmv with e | e <;> rw [e] at hcn
          · rcases dg_mv1 (flipX σ (cf j).1) (flipO σ (gviewF cf j)) with ⟨-, hb⟩ | hb <;>
              rw [hb] at hcn <;> rw [hcn] at hA' <;> dsimp only at hA' <;> exact absurd hA' (by decide)
          · rcases dg_mv2 (flipX σ (cf j).1) (flipO σ (gviewF cf j)) with ⟨-, hb⟩ | hb <;>
              rw [hb] at hcn <;> rw [hcn] at hA' <;> dsimp only at hA' <;> exact absurd hA' (by decide)
    · rcases wo_col inst r d hadm t j with hcc | ⟨a, cf, σ, hev, hph, hσ, -, hcl, -, hcn, hcg⟩
      · rw [hcc] at hj; exact absurd hj hS
      have hd : (bRule (flipX σ (cf j).1) (cf j).2 (flipO σ (gviewF cf j))).1 ∈ dodgeFam := by
        rw [← hcn]; exact hSD _ hj
      rcases dg_src _ _ _ hd with e | e | e | e | e | e
      · -- from `off`/`mid`
        have hom : colAt r t j = cOff ∨ colAt r t j = cMid := Or.inl (hcl.symm.trans e)
        have hset : (gRule σ (cf j).1 (cf j).2 (gviewF cf j)).1 ∈
            ({cAlign1, cMv1, cAlign1o} : Finset Col) := by
          rw [gRule_eq]
          obtain ⟨-, -, -, hsel⟩ := dg_off _ _ _ (Or.inl e) hd
          rcases hsel with ⟨-, hb⟩ | ⟨-, -, hb | hb⟩ <;> rw [hb] <;> dsimp only <;> decide
        obtain ⟨s₀, h1, h2, hev0, hid0, -, hnc, hhi, hsel⟩ := hAH.2 j a cf hph hom ⟨σ, hσ, hset⟩
        have hsince := dg_since inst r d hadm j s₀ hev0 hid0 t hnc
        refine ⟨s₀, h1, by omega, hev0, hid0, ?_, fun v hv1 hv2 hlv hiv => ?_, hhi,
          fun hA' => (hsel ⟨σ, hσ, ?_⟩).2⟩
        · rw [← (hsince t h2 le_rfl).2.2]; exact hom
        · rcases Nat.lt_or_ge v t with hvt | hvt
          · rw [(hsince v hv1 hvt.le).1] at hiv; cases hiv
          · rw [show v = t by omega, hev] at hlv; cases hlv
        · rw [← hcg]
          rw [← hcg] at hset
          revert hset hA'; generalize colAt r (t + 1) j = c; revert c; decide
      · have hom : colAt r t j = cOff ∨ colAt r t j = cMid := Or.inr (hcl.symm.trans e)
        have hset : (gRule σ (cf j).1 (cf j).2 (gviewF cf j)).1 ∈
            ({cAlign1, cMv1, cAlign1o} : Finset Col) := by
          rw [gRule_eq]
          obtain ⟨-, -, -, hsel⟩ := dg_off _ _ _ (Or.inr e) hd
          rcases hsel with ⟨-, hb⟩ | ⟨-, -, hb | hb⟩ <;> rw [hb] <;> dsimp only <;> decide
        obtain ⟨s₀, h1, h2, hev0, hid0, -, hnc, hhi, hsel⟩ := hAH.2 j a cf hph hom ⟨σ, hσ, hset⟩
        have hsince := dg_since inst r d hadm j s₀ hev0 hid0 t hnc
        refine ⟨s₀, h1, by omega, hev0, hid0, ?_, fun v hv1 hv2 hlv hiv => ?_, hhi,
          fun hA' => (hsel ⟨σ, hσ, ?_⟩).2⟩
        · rw [← (hsince t h2 le_rfl).2.2]; exact hom
        · rcases Nat.lt_or_ge v t with hvt | hvt
          · rw [(hsince v hv1 hvt.le).1] at hiv; cases hiv
          · rw [show v = t by omega, hev] at hlv; cases hlv
        · rw [← hcg]
          rw [← hcg] at hset
          revert hset hA'; generalize colAt r (t + 1) j = c; revert c; decide
      · exfalso; apply hS; rw [← hcl]; rcases e with e | e <;> rw [e] <;> decide
      · exfalso; apply hS; rw [← hcl, e]; decide
      · exfalso; apply hS; rw [← hcl, e]; decide
      · rw [e] at hcn
        rcases dg_mv3 (flipX σ (cf j).1) (flipO σ (gviewF cf j)) with ⟨-, hb⟩ | hb <;>
          rw [hb] at hcn <;> rw [hcn] at hj <;> dsimp only at hj <;> exact absurd hj (by decide)
  · rcases rstep inst r d hadm t j with ⟨hp, hcc, hph0, -⟩ | ⟨hev, hid, hp, hcc, hph1⟩ |
        ⟨-, a, cf', -, -, -, -, σ, -, -, hpn, -⟩ | ⟨y', q, -, -, -, -, hp1⟩ | ⟨y', -, -, -, -, hp1⟩
    · rw [hph0] at hph
      rw [hcc] at hom
      obtain ⟨s₀, h1, h2, hev0, hid0, hcf, hnc, hhi, hsel⟩ := hAH.2 j a' cf hph hom hex
      refine ⟨s₀, h1, by omega, hev0, hid0, hcf, fun v hv1 hv2 hc => ?_, hhi, fun hs => ?_⟩
      · rcases Nat.lt_or_ge v t with hvt | hvt
        · exact hnc v hv1 hvt hc
        · rw [show v = t by omega] at hc
          exact wo_comp_moving r t j a' cf hph hc a' cf (hph0.trans hph)
      · obtain ⟨hpos, hpiv⟩ := hsel hs
        exact ⟨hp.trans hpos, hpiv⟩
    · rw [hph1] at hph
      injection hph with ha hcf
      subst hcf
      rw [hcc] at hom
      -- no expansion: `ExpNoDodge` at `t + 1` refuses the held output
      have hnE1 : ¬ (colAt r (t + 1) x ∈ expFam ∨ colAt r (t + 1) y ∈ expFam) := by
        intro hE
        obtain ⟨σ, hσ, hs⟩ := hex
        exact (hX hE j).2 a' _ (by rw [hph1, ha]) (by rw [hcc]; exact hom) σ hσ hs
      have hjx : j ≠ x := by
        intro h; rw [h] at hom
        have := W.arr t ht le_rfl |>.2.2.1.1
        rcases hom with e | e <;> rw [e] at this <;> exact absurd this (by decide)
      have hjy : j ≠ y := by
        intro h; rw [h] at hom
        have := W.arr t ht le_rfl |>.2.2.1.2.1
        rcases hom with e | e <;> rw [e] at this <;> exact absurd this (by decide)
      have hact : Acts r t j := Or.inl hev
      have hnE : ¬ (colAt r t x ∈ expFam ∨ colAt r t y ∈ expFam) := by
        rw [← (unch_of inst r d hadm t hact x (Ne.symm hjx)).2.1,
          ← (unch_of inst r d hadm t hact y (Ne.symm hjy)).2.1]
        exact hnE1
      obtain ⟨σ0, hσ0, hs0⟩ := hex
      have hF := wo_fresh W ht (fun s hs => hinv s (by omega)) j hom σ0 hσ0 hs0
      refine ⟨t, ht, by omega, hev, hid, rfl, fun v h1 h2 => absurd h2 (by omega), hF.1,
        fun ⟨σ1, hσ1, hs1⟩ => ⟨hp, fun l hl => ?_⟩⟩
      have hs1' : (gRule σ1 (r.posAt t j) (colAt r t j) (viewAt r t j)).1 ∈
          ({cAlign1, cMv1, cAlign1o} : Finset Col) := by
        have key : ∀ c : Col, c ∈ ({cAlign1, cAlign1o} : Finset Col) →
            c ∈ ({cAlign1, cMv1, cAlign1o} : Finset Col) := by decide
        exact key _ hs1
      have h8 := (wo_fresh W ht (fun s hs => hinv s (by omega)) j hom σ1 hσ1 hs1').2 hs1 hnE
      rw [wo_piv0 (hH t₀ le_rfl ht).1 l hl]
      exact h8
    · rw [hpn] at hph; cases hph
    · rw [hp1] at hph; cases hph
    · rw [hp1] at hph; cases hph

open PhaseCertArrExp PhaseCertArrDodge in
/-- **`OffClear` and `Landed` at the successor**: outside an expansion the pivots stay and an
`off`/`mid` robot was `off`/`mid` (same point) or lands from `align2` inside the box of `DodgePart`
(3); at the entry the anchor is the window of `t`; while an expansion lasts the anchor is kept
(`exp_keep`) and no robot lands (`ExpNoDodge`); at the exit the window is `(c, 2R)`. -/
theorem wo_offland {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ)
    (ht : t₀ ≤ t) (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hinv : ∀ s ≤ t + 1, Inv r s)
    (hent : Entrants r {x, y} (t + 1)) (hX : ExpNoDodge r x y (t + 1))
    (hA : ArrInv r x y t₀ (t + 1)) :
    OffClear r x y t₀ (t + 1) ∧ Landed r x y t₀ (t + 1) := by
  have W := wo_W (d := d) hadm hH hWin hent hX hA
  have hC := wo_ctx inst r d hadm x y t₀ t ht hH hWin hinv hent hA
  have hAux1 : Aux r x y t₀ (t + 1) := aux_step inst r d hadm x y t₀ t hC
  have hAux0 : Aux r x y t₀ t := hC.2.2.2.2 t ht le_rfl
  obtain ⟨-, -, -, -, hOC, -, -, -, -, hLd, -, hEND, -⟩ := hWin t ht le_rfl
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
        (r.posAt (t + 1) l 0 = cxAt r x y (t + 1) → r.posAt (t + 1) l 1 + 8 < lpY r x t₀) ∧
        ((∃ s, t₀ ≤ s ∧ s ≤ t ∧ ¬ (colAt r s l = cOff ∨ colAt r s l = cMid)) →
          0 < |r.posAt (t + 1) l 0 - cxAt r x y (t + 1)| ∧
            |r.posAt (t + 1) l 0 - cxAt r x y (t + 1)| < radAt r x y (t + 1)) := by
    intro hn1 l hl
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
      have hO := hOC.2 hE0 c R e ⟨hW0.1.1, hW0.1.2.1, hW0.1.2.2.1⟩ l hl0
      have hR7 : 7 ≤ R := hW0.1.1
      rw [hpos, hst.1, hcx, hst.2, hrR]
      exact ⟨hO.1, fun hh => ⟨(hO.2 hh).1, by linarith [(hO.2 hh).2]⟩⟩
    · have hpf := dg_pf_of hP0 hE0
      have hxs := stay_pos inst r d hadm t x (by rcases hpf.1 with e | e | e <;> rw [e] <;> decide)
      have hys := stay_pos inst r d hadm t y (by rcases hpf.2 with e | e | e <;> rw [e] <;> decide)
      obtain ⟨hcx, hrd⟩ := dg_cx r x y hxs hys
      rw [hpos, hcx, hrd]
      rcases hprev with hl0 | ⟨hal, hnm⟩
      · exact ⟨hOC.1 hE0 l hl0, fun hh => hLd (Or.inl fun h => hE0 (Or.inl h)) l hl0 hh⟩
      · obtain ⟨-, -, -, hbox⟩ := hD0.2.2.1 l hal
        obtain ⟨h1, h2⟩ := hbox hnm
        have hpos' : 0 < |r.posAt t l 0 - cxAt r x y t| := by linarith
        refine ⟨fun h0 => ?_, fun _ => ⟨hpos', by linarith⟩⟩
        rw [h0, sub_self, abs_zero] at hpos'
        exact absurd hpos' (lt_irrefl 0)
  -- during the expansion: the anchor of `Aux`
  have hkey : (colAt r (t + 1) x ∈ expFam ∨ colAt r (t + 1) y ∈ expFam) →
      ∃ c R e, AuxW r x y t₀ (t + 1) c R e ∧
        ∀ l, (colAt r (t + 1) l = cOff ∨ colAt r (t + 1) l = cMid) →
          (r.posAt (t + 1) l 0 = c → r.posAt (t + 1) l 1 + 8 < lpY r x t₀) ∧
          ((∃ s, t₀ ≤ s ∧ s ≤ t ∧ ¬ (colAt r s l = cOff ∨ colAt r s l = cMid)) →
            0 < |r.posAt (t + 1) l 0 - c| ∧ |r.posAt (t + 1) l 0 - c| < R) := by
    intro hE1
    by_cases hE0 : colAt r t x ∈ expFam ∨ colAt r t y ∈ expFam
    · obtain ⟨c, R, e, hW0⟩ := hAux0.2 hE0
      refine ⟨c, R, e, exp_keep inst r d hadm x y t₀ t c R e ⟨hC, hW0, hE0, hE1⟩,
        fun l hl => ?_⟩
      obtain ⟨hpos, hprev⟩ := wo_om_prev inst r d hadm t l hl
      have hl0 : colAt r t l = cOff ∨ colAt r t l = cMid := by
        rcases hprev with h | ⟨h, -⟩
        · exact h
        · exact absurd (show colAt r t l ∈ dodgeFam by rw [h]; decide) (hEND hE0 l).1
      rw [hpos]
      exact hOC.2 hE0 c R e ⟨hW0.1.1, hW0.1.2.1, hW0.1.2.2.1⟩ l hl0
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
      refine ⟨c, R, e, hW1, fun l hl => ?_⟩
      have hlp : l ≠ p := by
        intro h; rw [h] at hl
        rcases hl with e' | e' <;> rw [e'] at hpE <;> exact absurd hpE (by decide)
      obtain ⟨hlpos, hlcol, -⟩ := unch_of inst r d hadm t (Or.inr (Or.inl hev)) l hlp
      have hl0 : colAt r t l = cOff ∨ colAt r t l = cMid := by rw [← hlcol]; exact hl
      rw [hlpos, ← hcx, hst.1, ← hrR, hst.2]
      exact ⟨hOC.1 hE0 l hl0, fun hh => hLd (Or.inl fun h => hE0 (Or.inl h)) l hl0 hh⟩
  refine ⟨⟨fun hn l hl hx => (hpre hn l hl).1 hx, fun hE1 c' R' e' hanc l hl => ?_⟩,
    fun hg l hl hh => ?_⟩
  · obtain ⟨c, R, e, hW1, hk⟩ := hkey hE1
    obtain ⟨rfl, rfl, -⟩ :=
      wo_anchor_unique ⟨hW1.1.1, hW1.1.2.1, hW1.1.2.2.1⟩ hanc hP1.1 hP1.2.1
    obtain ⟨h1, h2⟩ := hk l hl
    exact ⟨h1, fun hh => h2 (hhist l hl hh)⟩
  · have hh' := hhist l hl hh
    by_cases hE1 : colAt r (t + 1) x ∈ expFam ∨ colAt r (t + 1) y ∈ expFam
    · obtain ⟨c, R, e, hW1, hk⟩ := hkey hE1
      obtain ⟨q, p, hqp, hq⟩ : ∃ q p, ((q = x ∧ p = y) ∨ (q = y ∧ p = x)) ∧
          colAt r (t + 1) q ∉ expFam := by
        rcases hg with h | h
        · exact ⟨x, y, Or.inl ⟨rfl, rfl⟩, h⟩
        · exact ⟨y, x, Or.inr ⟨rfl, rfl⟩, h⟩
      obtain ⟨hcx, hrad⟩ := wo_geom hW1.1 q p hqp (dg_piv_cases _ (hqpiv p q hqp (t + 1) hP1) hq)
      obtain ⟨g1, g2⟩ := (hk l hl).2 hh'
      have hR7 : 7 ≤ R := hW1.1.1
      have hR : R ≤ radAt r x y (t + 1) := by
        rcases hrad with ⟨h, -⟩ | ⟨h, -⟩
        · rw [h]
        · rw [h]; linarith
      rw [hcx]
      exact ⟨g1, by linarith⟩
    · exact (hpre hE1 l hl).2 hh'

open PhaseCertArrExp PhaseCertArrDodge in
/-- **`AlignPath` and `AlignPathMv` at the successor**: an aligning robot that does not act keeps
its path (the pivots wait, `DodgePart`), an arrival uses `AlignPathMv` at `t`, a *Compute* uses
`StaleClear`, a fresh idle *Look* of another robot uses `FreshLookClear`, and every other
reservation shrinks (`si_res_step`). -/
theorem wo_path {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ)
    (ht : t₀ ≤ t) (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s)
    (hFL : FreshLookClear r x y t₀ t) (hSC : StaleClear r x y t₀ t) :
    AlignPath r x y (t + 1) ∧ AlignPathMv r x y (t + 1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨⟨-, -, -, hAPM, -⟩, hAP, -⟩, -⟩ :=
    hWin t ht le_rfl
  have hD0 : DodgePart r x y t₀ t := (hH t ht le_rfl).2.2.2.2.1
  have hstill : ∀ i, (colAt r t i = cAlign1 ∨ colAt r t i = cAlign1o) →
      r.posAt (t + 1) x = r.posAt t x ∧ r.posAt (t + 1) y = r.posAt t y := by
    intro i hi
    obtain ⟨ha, hb⟩ := hD0.2.2.2.2.2.2.2 ⟨i, by rcases hi with e | e <;> rw [e] <;> decide⟩
    exact ⟨stay_pos inst r d hadm t x (by rcases ha with e | e | e <;> rw [e] <;> decide),
      stay_pos inst r d hadm t y (by rcases hb with e | e | e <;> rw [e] <;> decide)⟩
  have hend : ∀ i, (colAt r t i = cAlign1 ∨ colAt r t i = cAlign1o) → ∀ p, (p = x ∨ p = y) →
      (r.posAt (t + 1) p 0 + cxAt r x y (t + 1)) / 2 = (r.posAt t p 0 + cxAt r x y t) / 2 := by
    intro i hi p hp
    obtain ⟨hxs, hys⟩ := hstill i hi
    rw [(dg_cx r x y hxs hys).1]
    rcases hp with h | h <;> rw [h]
    · rw [hxs]
    · rw [hys]
  have hsd : ∀ i, (colAt r t i = cAlign1 ∨ colAt r t i = cAlign1o) → ∀ p, (p = x ∨ p = y) →
      cxAt r x y (t + 1) = cxAt r x y t ∧ r.posAt (t + 1) p 0 = r.posAt t p 0 := by
    intro i hi p hp
    obtain ⟨hxs, hys⟩ := hstill i hi
    refine ⟨(dg_cx r x y hxs hys).1, ?_⟩
    rcases hp with h | h <;> rw [h]
    · rw [hxs]
    · rw [hys]
  refine ⟨fun i hi hidle p hp hs l hli z hz => ?_, fun i yv hi hmv p hp hs l hli z hz => ?_⟩
  · by_cases hL : r.ev t = .look l ∧ (r.state t).phase l = .idle
    · exact (hFL l hL.1 hL.2).1 i (Ne.symm hli) hi hidle p hp hs z hz
    rcases rstep inst r d hadm t i with ⟨hpi, hcc, hph0, -⟩ | ⟨-, -, -, -, hph1⟩ |
        ⟨-, a, cf, -, -, -, -, σ, -, -, hpn, -⟩ | ⟨y', q, -, -, -, -, hp1⟩ |
        ⟨y', -, hph0, hpi, hcc, -⟩
    · have hi0 : colAt r t i = cAlign1 ∨ colAt r t i = cAlign1o := by rw [← hcc]; exact hi
      rw [hpi, hend i hi0 p hp] at hz
      rw [hpi, hcc, (hsd i hi0 p hp).1, (hsd i hi0 p hp).2] at hs
      rw [hpi]
      exact wo_tr r t l hL z _ (hAP i hi0 (hph0.symm.trans hidle) p hp hs l hli z hz)
    · rw [hph1] at hidle; cases hidle
    · rw [hpn] at hidle; cases hidle
    · rw [hp1] at hidle; cases hidle
    · have hi0 : colAt r t i = cAlign1 ∨ colAt r t i = cAlign1o := by rw [← hcc]; exact hi
      rw [hpi, hend i hi0 p hp] at hz
      rw [hpi, hcc, (hsd i hi0 p hp).1, (hsd i hi0 p hp).2] at hs
      rw [hpi]
      exact wo_tr r t l hL z _ (hAPM i y' hi0 hph0 p hp hs l hli z hz)
  · by_cases hL : r.ev t = .look l ∧ (r.state t).phase l = .idle
    · exact (hFL l hL.1 hL.2).2.1 i yv (Ne.symm hli) hi hmv p hp hs z hz
    rcases rstep inst r d hadm t i with ⟨-, hcc, hph0, -⟩ | ⟨-, -, -, -, hph1⟩ |
        ⟨hev, -⟩ | ⟨y', q, -, hph0, -, hcc, hp1⟩ | ⟨y', -, -, -, -, hp1⟩
    · have hi0 : colAt r t i = cAlign1 ∨ colAt r t i = cAlign1o := by rw [← hcc]; exact hi
      rw [hend i hi0 p hp] at hz
      rw [hcc, (hsd i hi0 p hp).1, (hsd i hi0 p hp).2] at hs
      exact wo_tr r t l hL z _ (hAPM i yv hi0 (hph0.symm.trans hmv) p hp hs l hli z hz)
    · rw [hph1] at hmv; cases hmv
    · exact hSC.1 i yv hev hi hmv p hp hs l hli z hz
    · have hi0 : colAt r t i = cAlign1 ∨ colAt r t i = cAlign1o := by rw [← hcc]; exact hi
      rw [hp1] at hmv
      injection hmv with hyy
      subst hyy
      rw [hend i hi0 p hp] at hz
      rw [hcc, (hsd i hi0 p hp).1, (hsd i hi0 p hp).2] at hs
      exact wo_tr r t l hL z _ (hAPM i _ hi0 hph0 p hp hs l hli z hz)
    · rw [hp1] at hmv; cases hmv

/-- **#3797 piece**: `Win` clauses OffClear, Landed, AlignHist, AlignPath, AlignPathMv at the successor (win_off). -/
theorem win_off (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k)
    (x y : Fin k) (t₀ t : ℕ) (hxy : ({x, y} : Finset (Fin k)) = {a, b}) (ht : t₀ ≤ t)
    (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hinv : ∀ s ≤ t + 1, Inv r s)
    (hent : Entrants r {a, b} (t + 1)) (hno : NoEntryRule r {a, b} t)
    (hX : ExpNoDodge r x y (t + 1)) (hA : ArrInv r x y t₀ (t + 1))
    (hFL : FreshLookClear r x y t₀ t) (hSC : StaleClear r x y t₀ t) :
    OffClear r x y t₀ (t + 1) ∧ Landed r x y t₀ (t + 1) ∧ AlignHist r t₀ (t + 1) ∧
      AlignPath r x y (t + 1) ∧ AlignPathMv r x y (t + 1) := by
  have _hk := hk
  have _hinj := hinj
  have _hfat := hfat
  have _hno := hno
  have hent' : Entrants r {x, y} (t + 1) := by rw [hxy]; exact hent
  obtain ⟨hOC, hLd⟩ := wo_offland inst r d hadm x y t₀ t ht hH hWin hinv hent' hX hA
  obtain ⟨hAP, hAPM⟩ := wo_path inst r d hadm x y t₀ t ht hH hWin hFL hSC
  exact ⟨hOC, hLd, wo_hist inst r d hadm x y t₀ t ht hH hWin hinv hent' hX hA, hAP, hAPM⟩

/-! ## (L) the anchored landing box (#3721, 18 Dec strategy ruling) -/

open PhaseCertArrExp PhaseCertArrDodge in
/-- **Preservation** of (L) by one step: before the expansion the pivots are still (an `align2`
landing gives the box from `DodgePart` (3)); at the entry the anchor is `(cxAt, radAt)`; during
the expansion the `Aux` anchor is kept (`exp_keep`) and is unique; at the exit `cxAt = c`,
`radAt = 2 R`. -/
theorem landBox_step {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ)
    (ht : t₀ ≤ t) (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hinv : ∀ s ≤ t + 1, Inv r s)
    (hent : Entrants r {x, y} (t + 1)) (hX : ExpNoDodge r x y (t + 1))
    (hA : ArrInv r x y t₀ (t + 1)) (hL : LandBox r x y t₀ t) :
    LandBox r x y t₀ (t + 1) := by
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
        8 * |r.posAt (t + 1) l 0 - cxAt r x y (t + 1)| ≤ 5 * radAt r x y (t + 1) := by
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
      rw [hpos, hst.1, hcx, hst.2, hrR]
      linarith
    · have hpf := dg_pf_of hP0 hE0
      have hxs := stay_pos inst r d hadm t x (by rcases hpf.1 with e | e | e <;> rw [e] <;> decide)
      have hys := stay_pos inst r d hadm t y (by rcases hpf.2 with e | e | e <;> rw [e] <;> decide)
      obtain ⟨hcx, hrd⟩ := dg_cx r x y hxs hys
      rw [hpos, hcx, hrd]
      rcases hprev with hl0 | ⟨hal, hnm⟩
      · exact hL.1 hE0 l hl0 hh
      · obtain ⟨-, -, -, hbox⟩ := hD0.2.2.1 l hal
        exact (hbox hnm).2
  -- during the expansion: the anchor of `Aux`
  have hkey : (colAt r (t + 1) x ∈ expFam ∨ colAt r (t + 1) y ∈ expFam) →
      ∃ c R e, AuxW r x y t₀ (t + 1) c R e ∧
        ∀ l, (colAt r (t + 1) l = cOff ∨ colAt r (t + 1) l = cMid) →
          (∃ s, t₀ ≤ s ∧ s ≤ t ∧ ¬ (colAt r s l = cOff ∨ colAt r s l = cMid)) →
          4 * |r.posAt (t + 1) l 0 - c| ≤ 5 * R := by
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
      rw [hlpos, ← hcx, hst.1, ← hrR, hst.2]
      have h8 := hL.1 hE0 l hl0 hh
      have h0 := abs_nonneg (r.posAt t l 0 - cxAt r x y t)
      linarith
  refine ⟨fun hn l hl hh => hpre hn l hl (hhist l hl hh), fun hE1 c' R' e' hanc l hl hh => ?_⟩
  obtain ⟨c, R, e, hW1, hk⟩ := hkey hE1
  obtain ⟨rfl, rfl, -⟩ :=
    wo_anchor_unique ⟨hW1.1.1, hW1.1.2.1, hW1.1.2.2.1⟩ hanc hP1.1 hP1.2.1
  exact hk l hl (hhist l hl hh)

/-- (L) gives the `Landed` upper bound at every height, with `5/8` in place of `1`. -/
theorem landBox_lt_rad {x c R : ℝ} (hR : 0 < R) (h : 8 * |x - c| ≤ 5 * R) : |x - c| < R := by
  linarith

/-! ## (P) the persistent selector history (18 Dec ruling, #3721)

Every robot of `waitingCol` carries the *levels* of its selections: the height of its last executed
selection (the *Compute* turning `off`/`mid` into `align1`/`align1o`, `SelRecE`), and the height of
a pending one (a held `off`/`mid` snapshot whose rule outputs `align1`/`align1o`, `SelPend`).  A
robot keeps the level of its last executed selection after it lands (it is then exactly `3`
above it), so the record is persistent.  `SelHist`: (E1) heights relative to the executed level;
(E2) every aligning robot has one; (Pair) two levels of distinct robots are never strictly less
than `3` apart unless equal; (U) a robot without an executed selection is not above any level of
another robot.  Initialization: `selHist_init`.  Preservation by every event, fresh *Look*s while
other selections are pending included (`al_low`-type sight at the fresh *Look*, `sh_low`):
`selHist_step`.  Consequence (band exclusion for #3987): `selHist_band`. -/

/-- A fresh selecting *Look* of `y` at `t`. -/
def SelFresh {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (y : Fin k) : Prop :=
  r.ev t = .look y ∧ (r.state t).phase y = .idle ∧ (colAt r t y = cOff ∨ colAt r t y = cMid) ∧
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ((gRule σ (r.posAt t y) (colAt r t y) (viewAt r t y)).1 = cAlign1 ∨
        (gRule σ (r.posAt t y) (colAt r t y) (viewAt r t y)).1 = cAlign1o)

/-- A robot of `waitingCol` is more than `5` below `L_p` (`DodgePart` (1), (2)). -/
theorem sh_below {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {a b : Fin k} {t₀ t : ℕ} (hA : ArrInv r a b t₀ t) (l : Fin k)
    (hl : colAt r t l ∈ waitingCol) : r.posAt t l 1 + 5 < lpY r a t₀ := by
  have hD := hA.2.2.2.1
  rcases PhaseCertArrRest.ar_wait_cases _ hl with h | h | h | h | h
  · rcases hD.1 l (Or.inl h) with h8 | ⟨h5, -⟩ <;> linarith
  · rcases hD.1 l (Or.inr h) with h8 | ⟨h5, -⟩ <;> linarith
  · exact (hD.2.1 l (Or.inl h)).1
  · exact (hD.2.1 l (Or.inr (Or.inl h))).1
  · exact (hD.2.1 l (Or.inr (Or.inr h))).1

open PhaseCertArrExp PhaseCertArrDodge in
/-- **Sight at a fresh selecting *Look*** (as `PhaseCertArrLook.al_low`): every robot of
`waitingCol` is not above the selector. -/
theorem sh_low {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {a b : Fin k} {t₀ t : ℕ} (W : DgW inst r d a b t₀ t) (ht : t₀ ≤ t)
    (hinvt : Inv r t) (j : Fin k) (hom : colAt r t j = cOff ∨ colAt r t j = cMid) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hout : (gRule σ (r.posAt t j) (colAt r t j) (viewAt r t j)).1 = cAlign1 ∨
      (gRule σ (r.posAt t j) (colAt r t j) (viewAt r t j)).1 = cAlign1o)
    (l : Fin k) (hl : colAt r t l ∈ waitingCol) : r.posAt t l 1 ≤ r.posAt t j 1 := by
  have hb : (gRule σ (r.posAt t j) (colAt r t j) (viewAt r t j)).1 =
      (bRule (flipX σ (r.posAt t j)) (colAt r t j) (flipO σ (viewAt r t j))).1 := rfl
  have hd : (bRule (flipX σ (r.posAt t j)) (colAt r t j) (flipO σ (viewAt r t j))).1 ∈
      dodgeFam := by
    rw [← hb]; rcases hout with h | h <;> rw [h] <;> decide
  obtain ⟨hT, -, hsec, -⟩ := dg_off _ _ _ hom hd
  obtain ⟨hpY, -, -⟩ := dg_view W t ht le_rfl j hσ hT
  by_contra hlt
  push Not at hlt
  have hlj : l ≠ j := by rintro rfl; exact lt_irrefl _ hlt
  obtain ⟨f, hfj, hf1, hf2, -, hsee⟩ :=
    sees_up_of_above (r.posAt t) (sep_of_inv r t hinvt) j l hlj hlt
  have hmem : (flipX σ (r.posAt t f), colAt r t f) ∈ flipO σ (viewAt r t j) :=
    flipO_mem_view r t j f σ (Or.inr ⟨hfj, hsee⟩)
  have hl5 := sh_below (W.arr t ht le_rfl).2 l hl
  have hlow : (flipX σ (r.posAt t f), colAt r t f) ∈ lowS (flipO σ (viewAt r t j)) := by
    refine Finset.mem_filter.2 ⟨hmem, ?_⟩
    show flipX σ (r.posAt t f) 1 < pY (flipO σ (viewAt r t j))
    rw [flip_apply1, hpY]; linarith
  have hne : (lowS (flipO σ (viewAt r t j))).Nonempty := ⟨_, hlow⟩
  have hle : flipX σ (r.posAt t f) 1 ≤ secY (flipO σ (viewAt r t j)) := by
    unfold secY; rw [dite_eq_left hne]
    exact Finset.le_sup' (fun x : P × Col => x.1 1) hlow
  rw [← hsec, flip_apply1, flip_apply1] at hle
  linarith

/-- An `align2` robot always returns to `cOff` and stays at its own position `p`, whatever view `O` it has. -/
theorem sh_al2 (p : P) (O : Finset (P × Col)) : bRule p cAlign2 O = (cOff, p) := by
  simp (config := {decide := true}) only [bRule, ite_true, ite_false]

open PhaseCertArrDodge in
/-- An `off`/`mid` robot never outputs `align2`. -/
theorem sh_off_not_al2 {σ : ℝ} (p : P) (c : Col) (O : Finset (P × Col))
    (hc : c = cOff ∨ c = cMid) : (gRule σ p c O).1 ≠ cAlign2 := by
  intro h
  have e1 : (gRule σ p c O).1 = (bRule (flipX σ p) c (flipO σ O)).1 := rfl
  have hd : (bRule (flipX σ p) c (flipO σ O)).1 ∈ dodgeFam := by rw [← e1, h]; decide
  obtain ⟨-, -, -, hcase⟩ := dg_off _ _ _ hc hd
  rw [e1] at h
  rcases hcase with ⟨-, hb⟩ | ⟨-, -, hb | hb⟩ <;> rw [hb] at h <;>
    (dsimp only at h; exact absurd h (by decide))

open PhaseCertArrDodge in
/-- **The target of an executed selection** is exactly `3` higher. -/
theorem sh_exec_tgt {σ : ℝ} (p : P) (c : Col) (O : Finset (P × Col))
    (hc : c = cOff ∨ c = cMid)
    (h : (gRule σ p c O).1 = cAlign1 ∨ (gRule σ p c O).1 = cAlign1o) :
    (gRule σ p c O).2 1 = p 1 + 3 := by
  have e1 : (gRule σ p c O).1 = (bRule (flipX σ p) c (flipO σ O)).1 := rfl
  have e2 : (gRule σ p c O).2 = flipX σ (bRule (flipX σ p) c (flipO σ O)).2 := rfl
  rw [e1] at h
  rw [e2]
  have hd : (bRule (flipX σ p) c (flipO σ O)).1 ∈ dodgeFam := by
    rcases h with h | h <;> rw [h] <;> decide
  obtain ⟨-, -, -, hcase⟩ := dg_off _ _ _ hc hd
  rcases hcase with ⟨-, hb⟩ | ⟨-, -, hb | hb⟩
  · rw [hb] at h; dsimp only at h
    rcases h with h | h <;> exact absurd h (by decide)
  · rw [hb, flip_apply1]; dsimp only; rw [dg_up1, flip_apply1]
  · rw [hb, flip_apply1]; dsimp only; rw [dg_up1, flip_apply1]

open PhaseCertArrDodge in
/-- **Any other *Compute* of a waiting robot keeps its height** (target at its own height). -/
theorem sh_keep_tgt {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (c : Col) (O : Finset (P × Col))
    (hc : c ∈ waitingCol) (hw : (gRule σ p c O).1 ∈ waitingCol)
    (hn : ¬ ((c = cOff ∨ c = cMid) ∧
      ((gRule σ p c O).1 = cAlign1 ∨ (gRule σ p c O).1 = cAlign1o))) :
    (gRule σ p c O).2 1 = p 1 := by
  have e2 : (gRule σ p c O).2 = flipX σ (bRule (flipX σ p) c (flipO σ O)).2 := rfl
  have hom_case : (c = cOff ∨ c = cMid) → (gRule σ p c O).2 1 = p 1 := by
    intro hom
    have h' : (gRule σ p c O).1 = cOff ∨ (gRule σ p c O).1 = cMid := by
      rcases PhaseCertArrRest.ar_wait_cases _ hw with h' | h' | h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
      · exact absurd ⟨hom, Or.inl h'⟩ hn
      · exact absurd h' (sh_off_not_al2 p c O hom)
      · exact absurd ⟨hom, Or.inr h'⟩ hn
    rw [offmid_grule_tgt hσ p c O h']
  rcases PhaseCertArrRest.ar_wait_cases _ hc with h | h | h | h | h
  · exact hom_case (Or.inl h)
  · exact hom_case (Or.inr h)
  · rw [e2, flip_apply1]
    rcases dg_al1 (flipX σ p) c (Or.inl h) (flipO σ O) with ⟨-, hb⟩ | hb <;> rw [hb]
    · exact (dg_v1 _ _).trans (flip_apply1 σ p)
    · exact flip_apply1 σ p
  · subst h
    rw [e2, flip_apply1, sh_al2]; dsimp only; rw [flip_apply1]
  · rw [e2, flip_apply1]
    rcases dg_al1 (flipX σ p) c (Or.inr h) (flipO σ O) with ⟨-, hb⟩ | hb <;> rw [hb]
    · exact (dg_v1 _ _).trans (flip_apply1 σ p)
    · exact flip_apply1 σ p

open PhaseCertArrDodge in
/-- Sources of the aligning colours: an aligning colour, or an executed selection. -/
theorem sh_al_src {σ : ℝ} (p : P) (c : Col) (O : Finset (P × Col))
    (h : (gRule σ p c O).1 = cAlign1 ∨ (gRule σ p c O).1 = cAlign1o ∨
      (gRule σ p c O).1 = cAlign2) :
    (c = cAlign1 ∨ c = cAlign1o ∨ c = cAlign2) ∨
      ((c = cOff ∨ c = cMid) ∧ ((gRule σ p c O).1 = cAlign1 ∨ (gRule σ p c O).1 = cAlign1o)) := by
  have e1 : (gRule σ p c O).1 = (bRule (flipX σ p) c (flipO σ O)).1 := rfl
  have hw : (bRule (flipX σ p) c (flipO σ O)).1 ∈ waitingCol := by
    rw [← e1]; rcases h with h | h | h <;> rw [h] <;> decide
  have key : (c = cOff ∨ c = cMid) → ((c = cAlign1 ∨ c = cAlign1o ∨ c = cAlign2) ∨
      ((c = cOff ∨ c = cMid) ∧ ((gRule σ p c O).1 = cAlign1 ∨ (gRule σ p c O).1 = cAlign1o))) := by
    intro hom
    rcases h with h | h | h
    · exact Or.inr ⟨hom, Or.inl h⟩
    · exact Or.inr ⟨hom, Or.inr h⟩
    · exact absurd h (sh_off_not_al2 p c O hom)
  rcases PhaseCertArrRest.ar_wait_cases _ (PhaseCertArrRest.ar_wait_src _ _ _ hw) with
    hc | hc | hc | hc | hc
  · exact key (Or.inl hc)
  · exact key (Or.inr hc)
  · exact Or.inl (Or.inl hc)
  · exact Or.inl (Or.inr (Or.inr hc))
  · exact Or.inl (Or.inr (Or.inl hc))

/-- An `off`/`mid` robot does not move. -/
theorem sh_om_still {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (l : Fin k)
    (h : colAt r t l = cOff ∨ colAt r t l = cMid) : r.posAt (t + 1) l = r.posAt t l := by
  rcases PhaseCertArrDodge.dg_rstep inst r d hadm t l with ⟨hp, -, -⟩ | ⟨-, -, hp, -⟩ |
      ⟨-, a', cf, -, hp, -⟩ | ⟨y, q, -, hph, hseg, -, -⟩ | ⟨y, -, hph, hp, -, -⟩
  · exact hp
  · exact hp
  · exact hp
  · rw [offmid_pending inst r d hadm t l y h hph, segment_same] at hseg
    exact Set.mem_singleton_iff.1 hseg
  · rw [hp]; exact offmid_pending inst r d hadm t l y h hph

/-- A robot of `waitingCol` at `t + 1` was in `waitingCol` at `t`. -/
theorem sh_wait_prev {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (l : Fin k)
    (h : colAt r (t + 1) l ∈ waitingCol) : colAt r t l ∈ waitingCol := by
  rcases PhaseCertArrDodge.dg_rstep inst r d hadm t l with ⟨-, hc, -⟩ | ⟨-, -, -, hc, -⟩ |
      ⟨-, a', cf, -, -, -, hc1, σ, -, hcn, -⟩ | ⟨z, q, -, -, -, hc, -⟩ | ⟨z, -, -, -, hc, -⟩
  · rwa [hc] at h
  · rwa [hc] at h
  · rw [← hc1]; rw [hcn] at h
    exact PhaseCertArrRest.ar_wait_src (flipX σ (cf l).1) (cf l).2 (flipO σ (gviewF cf l)) h
  · rwa [hc] at h
  · rwa [hc] at h

/-- If `l` keeps the same colour at `t` and `t + 1`, then no selection was executed by `l` at `t`: an executed selection turns `off`/`mid` into `align1`/`align1o`. -/
theorem sh_nx_same {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {t : ℕ} {l : Fin k} (h : colAt r (t + 1) l = colAt r t l) : ¬ SelExec r l t := by
  rintro ⟨-, hom, hal⟩
  rw [h] at hal
  rcases hom with h1 | h1 <;> rw [h1] at hal <;> rcases hal with h2 | h2 <;>
    exact absurd h2 (by decide)

/-- A robot already in an aligning colour (`cAlign1`, `cAlign1o` or `cAlign2`) at `t` executes no selection at `t`, since a selection starts from `off` or `mid`. -/
theorem sh_nx_col {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {t : ℕ} {l : Fin k}
    (h : colAt r t l = cAlign1 ∨ colAt r t l = cAlign1o ∨ colAt r t l = cAlign2) :
    ¬ SelExec r l t := by
  rintro ⟨-, hom, -⟩
  rcases hom with h1 | h1 <;> rcases h with h2 | h2 | h2 <;> rw [h1] at h2 <;>
    exact absurd h2 (by decide)

/-- A last executed selection `u` of `y` in `[t₀, t + 1)` with `u < t` is already the last executed selection of `y` in `[t₀, t)`: no execution in `(u, t + 1)` and none in the shorter interval. -/
theorem sh_erec_prev {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {t₀ t : ℕ} {y : Fin k} {u : ℕ} (h : SelRecE r t₀ (t + 1) y u) (hu : u < t) :
    SelRecE r t₀ t y u :=
  ⟨h.1, hu, h.2.2.1, fun v h1 h2 => h.2.2.2 v h1 (by omega)⟩

/-- A last executed selection `u` of `y` in `[t₀, t)` remains the last one in `[t₀, t + 1)` when `y` executes no selection at `t`. -/
theorem sh_erec_next {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {t₀ t : ℕ} {y : Fin k} {u : ℕ} (h : SelRecE r t₀ t y u) (hn : ¬ SelExec r y t) :
    SelRecE r t₀ (t + 1) y u := by
  refine ⟨h.1, by have := h.2.1; omega, h.2.2.1, fun v h1 h2 => ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 h2) with h3 | rfl
  · exact h.2.2.2 v h1 h3
  · exact hn

/-- If `y` executes a selection at `t` and `t₀ ≤ t`, then `t` is the last executed selection of `y` in `[t₀, t + 1)`. -/
theorem sh_erec_now {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {t₀ t : ℕ} {y : Fin k} (ht : t₀ ≤ t) (h : SelExec r y t) : SelRecE r t₀ (t + 1) y t :=
  ⟨ht, Nat.lt_succ_self t, h, fun v h1 h2 => absurd h2 (by omega)⟩

/-- **A level at `t + 1`** is a level at `t`, or a fresh selecting *Look* at `t`. -/
theorem sh_lev_back {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (t₀ t : ℕ) (y : Fin k)
    (g : ℝ) (h : SelLev r t₀ (t + 1) y g) :
    SelLev r t₀ t y g ∨ (SelFresh r t y ∧ g = r.posAt t y 1) := by
  rcases h with ⟨u, hu, hg⟩ | ⟨⟨hom, a, cf, hph, σ, hσ, hout⟩, hg⟩
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hu.2.1) with hlt | heq
    · exact Or.inl (Or.inl ⟨u, sh_erec_prev hu hlt, hg⟩)
    · have hx : SelExec r y t := heq ▸ hu.2.2.1
      obtain ⟨hev, hom, hal⟩ := hx
      left; right
      refine ⟨?_, by rw [hg, heq]⟩
      rcases PhaseCertArrDodge.dg_rstep inst r d hadm t y with ⟨-, hc, -⟩ | ⟨he, -⟩ |
          ⟨-, a', cf', hph', -, -, -, σ', hσ', hcn, -⟩ | ⟨z, q, he, -⟩ | ⟨z, he, -⟩
      · exfalso; exact sh_nx_same hc ⟨hev, hom, hal⟩
      · rw [hev] at he; cases he
      · exact ⟨hom, a', cf', hph', σ', hσ', by rw [← hcn]; exact hal⟩
      · rw [hev] at he; cases he
      · rw [hev] at he; cases he
  · rcases PhaseCertArrDodge.dg_rstep inst r d hadm t y with ⟨hp, hc, hph'⟩ |
        ⟨he, hid, hp, hc, hph'⟩ | ⟨-, a', cf', -, -, -, -, σ', -, -, hmv⟩ |
        ⟨z, q, -, -, -, -, hmv⟩ | ⟨z, -, -, -, -, hmv⟩
    · left; right
      refine ⟨⟨by rw [← hc]; exact hom, a, cf, hph'.symm.trans hph, σ, hσ, hout⟩, by rw [hg, hp]⟩
    · right
      rw [hph'] at hph
      cases hph
      exact ⟨⟨he, hid, by rw [← hc]; exact hom, σ, hσ, hout⟩, by rw [hg, hp]⟩
    · rw [hmv] at hph; cases hph
    · rw [hmv] at hph; cases hph
    · rw [hmv] at hph; cases hph

open PhaseCertArrDodge in
/-- **Preservation** of (P) by one step. -/
theorem selHist_step {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k) (t₀ t : ℕ)
    (ht : t₀ ≤ t) (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r a b t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r a b t₀ s) (hinv : ∀ s ≤ t + 1, Inv r s)
    (hent : Entrants r {a, b} (t + 1)) (hX : ExpNoDodge r a b (t + 1))
    (hA : ArrInv r a b t₀ (t + 1)) (hS : SelHist r t₀ t) : SelHist r t₀ (t + 1) := by
  have W := wo_W hadm hH hWin hent hX hA
  have hinvt := hinv t (by omega)
  obtain ⟨hE1, hE2, hPair, hU⟩ := hS
  have hlev : ∀ m g, colAt r t m ∈ waitingCol → SelLev r t₀ t m g → g ≤ r.posAt t m 1 := by
    rintro m g hm (⟨u, hu, rfl⟩ | ⟨-, rfl⟩)
    · exact (hE1 m u hm hu).1
    · exact le_rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (E1)
    intro l u hl hu
    have hl0 := sh_wait_prev inst r d hadm t l hl
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hu.2.1) with hlt | heq
    · have hu0 := sh_erec_prev hu hlt
      have hnx : ¬ SelExec r l t := fun h => hu.2.2.2 t hlt (Nat.lt_succ_self t) h
      obtain ⟨g1, g2, g3, g4⟩ := hE1 l u hl0 hu0
      rcases dg_rstep inst r d hadm t l with ⟨hp, hc, hph⟩ | ⟨he, hid, hp, hc, hph⟩ |
          ⟨he, a', cf, hph0, hp, hp1, hc1, σ, hσ, hcn, hmv⟩ |
          ⟨z, q, he, hph0, hseg, hc, hmv⟩ | ⟨z, he, hph0, hp, hc, hmv⟩
      · rw [hp, hc, hph]; exact ⟨g1, g2, g3, g4⟩
      · have hnm : ∀ z : P, (r.state t).phase l ≠ .moving z := fun z h => by
          rw [hid] at h; cases h
        have h4 := g4 (Or.inl hnm)
        refine ⟨by rw [hp]; exact g1, by rw [hp]; exact g2, fun z hz => ?_,
          fun _ => by rw [hp]; exact h4⟩
        rw [hph] at hz; cases hz
      · have hnm : ∀ z : P, (r.state t).phase l ≠ .moving z := fun z h => by
          rw [hph0] at h; cases h
        have h4 := g4 (Or.inl hnm)
        have htg : (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).2 1 = (cf l).1 1 := by
          apply sh_keep_tgt hσ
          · rw [hc1]; exact hl0
          · rw [← hcn]; exact hl
          · rintro ⟨hom, hal⟩
            exact hnx ⟨he, by rw [← hc1]; exact hom, by rw [hcn]; exact hal⟩
        refine ⟨by rw [hp]; exact g1, by rw [hp]; exact g2, fun z hz => ?_,
          fun _ => by rw [hp]; exact h4⟩
        rw [hmv] at hz; cases hz
        rw [htg, hp1, h4]
      · have hz1 := g3 z hph0
        obtain ⟨τ, hτ0, hτ1, hco⟩ := PhaseCertArrExp.seg_coord hseg
        have hy := hco 1
        refine ⟨?_, ?_, fun z' hz' => ?_, fun h => ?_⟩
        · rw [hy, hz1]; nlinarith [mul_nonneg hτ0 (sub_nonneg.2 g2)]
        · rw [hy, hz1]; nlinarith [mul_nonneg (sub_nonneg.2 hτ1) (sub_nonneg.2 g2)]
        · rw [hmv] at hz'; cases hz'; exact hz1
        · rcases h with h | h
          · exact absurd hmv (h z)
          · rw [hc] at h
            have hc' := g4 (Or.inr h)
            rw [hy, hc', hz1]; ring
      · have hz1 := g3 z hph0
        refine ⟨by rw [hp, hz1]; linarith, by rw [hp, hz1], fun z' hz' => ?_,
          fun _ => by rw [hp]; exact hz1⟩
        rw [hmv] at hz'; cases hz'
    · have hx : SelExec r l t := heq ▸ hu.2.2.1
      rw [heq]
      obtain ⟨he, hom, hal⟩ := hx
      rcases dg_rstep inst r d hadm t l with ⟨-, hc, -⟩ | ⟨he', -⟩ |
          ⟨-, a', cf, hph0, hp, hp1, hc1, σ, hσ, hcn, hmv⟩ | ⟨z, q, he', -⟩ | ⟨z, he', -⟩
      · exact absurd ⟨he, hom, hal⟩ (sh_nx_same hc)
      · rw [he] at he'; cases he'
      · have htg := sh_exec_tgt (σ := σ) (cf l).1 (cf l).2 (gviewF cf l)
          (by rw [hc1]; exact hom) (by rw [← hcn]; exact hal)
        have hp' : r.posAt (t + 1) l 1 = r.posAt t l 1 := by rw [hp]
        refine ⟨le_of_eq hp'.symm, by linarith, fun z hz => ?_, fun h => ?_⟩
        · rw [hmv] at hz; cases hz; rw [htg, hp1]
        · exfalso
          rcases h with h | h
          · exact h _ hmv
          · rcases hal with h' | h'
            · exact h.1 h'
            · exact h.2 h'
      · rw [he] at he'; cases he'
      · rw [he] at he'; cases he'
  · -- (E2)
    intro l hl
    rcases dg_rstep inst r d hadm t l with ⟨-, hc, -⟩ | ⟨he, -, -, hc, -⟩ |
        ⟨he, a', cf, hph0, -, hp1, hc1, σ, hσ, hcn, -⟩ | ⟨z, q, he, -, -, hc, -⟩ |
        ⟨z, he, -, -, hc, -⟩
    · rw [hc] at hl; obtain ⟨u, hu⟩ := hE2 l hl; exact ⟨u, sh_erec_next hu (sh_nx_same hc)⟩
    · rw [hc] at hl; obtain ⟨u, hu⟩ := hE2 l hl; exact ⟨u, sh_erec_next hu (sh_nx_same hc)⟩
    · rw [hcn] at hl
      rcases sh_al_src (cf l).1 (cf l).2 (gviewF cf l) hl with h | ⟨hom, hal⟩
      · rw [hc1] at h
        obtain ⟨u, hu⟩ := hE2 l h
        exact ⟨u, sh_erec_next hu (sh_nx_col h)⟩
      · exact ⟨t, sh_erec_now ht ⟨he, by rw [← hc1]; exact hom, by rw [hcn]; exact hal⟩⟩
    · rw [hc] at hl; obtain ⟨u, hu⟩ := hE2 l hl; exact ⟨u, sh_erec_next hu (sh_nx_same hc)⟩
    · rw [hc] at hl; obtain ⟨u, hu⟩ := hE2 l hl; exact ⟨u, sh_erec_next hu (sh_nx_same hc)⟩
  · -- (Pair)
    intro l m hlm hl hm gl gm hgl hgm
    have hl0 := sh_wait_prev inst r d hadm t l hl
    have hm0 := sh_wait_prev inst r d hadm t m hm
    rcases sh_lev_back inst r d hadm t₀ t l gl hgl with hgl0 | ⟨hfl, rfl⟩ <;>
      rcases sh_lev_back inst r d hadm t₀ t m gm hgm with hgm0 | ⟨hfm, rfl⟩
    · exact hPair l m hlm hl0 hm0 gl gm hgl0 hgm0
    · obtain ⟨-, -, hom, σ, hσ, hout⟩ := hfm
      have h1 := hlev l gl hl0 hgl0
      have h2 := sh_low W ht hinvt m hom σ hσ hout l hl0
      rintro ⟨h3, -⟩; linarith
    · obtain ⟨-, hid, hom, σ, hσ, hout⟩ := hfl
      have h1 := hlev m gm hm0 hgm0
      have h2 := sh_low W ht hinvt l hom σ hσ hout m hm0
      rintro ⟨h3, h4⟩
      by_cases hEl : ∃ u, SelRecE r t₀ t l u
      · obtain ⟨u, hu⟩ := hEl
        have hnm : ∀ z : P, (r.state t).phase l ≠ .moving z := fun z h => by
          rw [hid] at h; cases h
        have hc3 := (hE1 l u hl0 hu).2.2.2 (Or.inl hnm)
        exact hPair m l (Ne.symm hlm) hm0 hl0 gm _ hgm0 (Or.inl ⟨u, hu, rfl⟩)
          ⟨by linarith, by linarith⟩
      · have := hU l m hlm hl0 (fun u hu => hEl ⟨u, hu⟩) hm0 gm hgm0
        linarith
    · exfalso
      have h := hfl.1.symm.trans hfm.1
      cases h
      exact hlm rfl
  · -- (U)
    intro z m hzm hz hnE hm g hg
    have hz0 := sh_wait_prev inst r d hadm t z hz
    have hm0 := sh_wait_prev inst r d hadm t m hm
    have hnE0 : ∀ u, ¬ SelRecE r t₀ t z u := fun u hu => by
      by_cases hx : SelExec r z t
      · exact hnE t (sh_erec_now ht hx)
      · exact hnE u (sh_erec_next hu hx)
    have hzc : colAt r t z = cOff ∨ colAt r t z = cMid := by
      rcases PhaseCertArrRest.ar_wait_cases _ hz0 with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · obtain ⟨u, hu⟩ := hE2 z (Or.inl h); exact absurd hu (hnE0 u)
      · obtain ⟨u, hu⟩ := hE2 z (Or.inr (Or.inr h)); exact absurd hu (hnE0 u)
      · obtain ⟨u, hu⟩ := hE2 z (Or.inr (Or.inl h)); exact absurd hu (hnE0 u)
    rw [sh_om_still inst r d hadm t z hzc]
    rcases sh_lev_back inst r d hadm t₀ t m g hg with hg0 | ⟨hfm, rfl⟩
    · exact hU z m hzm hz0 hnE0 hm0 g hg0
    · obtain ⟨-, -, hom, σ, hσ, hout⟩ := hfm
      exact sh_low W ht hinvt m hom σ hσ hout z hz0

/-- **Band exclusion** (#3987 (b3)): an `off`/`mid` robot is never strictly above an `align2`
robot by less than `3`: with an executed selection the two levels would be strictly less than `3`
apart (Pair, both exactly `3` below their robots by (E1)), without one it is not above the
`align2` robot's level (U). -/
theorem selHist_band {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {t₀ t : ℕ} (hS : SelHist r t₀ t) (i j : Fin k) (hij : i ≠ j)
    (hi : colAt r t i = cOff ∨ colAt r t i = cMid) (hj : colAt r t j = cAlign2) :
    ¬ (r.posAt t j 1 < r.posAt t i 1 ∧ r.posAt t i 1 < r.posAt t j 1 + 3) := by
  obtain ⟨hE1, hE2, hPair, hU⟩ := hS
  have hiW : colAt r t i ∈ waitingCol := by rcases hi with h | h <;> rw [h] <;> decide
  have hjW : colAt r t j ∈ waitingCol := by rw [hj]; decide
  obtain ⟨uj, huj⟩ := hE2 j (Or.inr (Or.inr hj))
  have hj3 := (hE1 j uj hjW huj).2.2.2 (Or.inr ⟨by rw [hj]; decide, by rw [hj]; decide⟩)
  rintro ⟨h1, h2⟩
  by_cases hEi : ∃ u, SelRecE r t₀ t i u
  · obtain ⟨ui, hui⟩ := hEi
    have hi3 := (hE1 i ui hiW hui).2.2.2
      (Or.inr ⟨by rcases hi with h | h <;> rw [h] <;> decide,
        by rcases hi with h | h <;> rw [h] <;> decide⟩)
    exact hPair i j hij hiW hjW _ _ (Or.inl ⟨ui, hui, rfl⟩) (Or.inl ⟨uj, huj, rfl⟩)
      ⟨by linarith, by linarith⟩
  · have := hU i j hij hiW (fun u hu => hEi ⟨u, hu⟩) hjW _ (Or.inl ⟨uj, huj, rfl⟩)
    linarith

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrStepWinOff

