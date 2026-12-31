module

public import MobilityMatters.Survey.MutualVisibility.Shared.LookSnap
public import MobilityMatters.Survey.MutualVisibility.Shared.FlDy
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Shared.DupExSegLin

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertLookS1Exp (piece of #3814)

**To prove** `look_arr_s1_exp`: on every admitted run of case S1, an idle *Look* of a robot showing `expansion`,
given the prefix certificate (`Inv` and `PhaseQ (G inst r Y a b)` up to `t`), keeps its new
reservation separated from every other one ([Bhagat2024Fat] §3.6, Lemma 3.11).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.6, Lemma 3.11 (case S1, arranged phase) | `look_arr_s1_exp` | PROVED |

Proof (hub task #3939). Before the first ready time the S1 clause `G` gives no robot the colour
`expansion`. After it (`PostQ`), `ExpPart` gives `cx0`, `R0 ≥ 7` with the looking pivot `i` at
`cx0 + ep R0` on `L_p` and the other pivot `q` on the side `-ep` at distance at least `R0` from
`cx0` (position and target).  `expRule` either keeps `i` in place or moves it to
`(vcX + sgn (p0 - vcX) vRad, p1)`; in its moving branch every seen `vertex` robot is on the
doubled circle of centre `(cx0, L_p)` (from clause 3 of `ExpPart` when the other pivot has moved,
from the view condition with `cx`, `rad`, `pY` computed from the two seen pivots otherwise), above
`L_p` (`VertexHigh`), so the equidistant point is `cx0` when at least two are seen (`ex_vc`) and
the target is `cx0 + ep 2R0`; with at most one, `vcX = p0` and the robot stays.  The new segment is on
`L_p` on the side `ep`; `off`/`mid` robots are more than `5` below `L_p` (`DodgePart`) and do not
move (held snapshots: `HeldNoEntry`, `ExpNoDodge`, `offmid_grule_tgt`); `vertex`/`emove`
reservations are at least `3` above (`VertexHigh`); there is no dodging robot (`ExpNoDodge`); the
other pivot's reservation is at least `2 R0 ≥ 14` away horizontally.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLookS1Exp

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-! ## Plane helpers -/

theorem ex_abs_y (a b : P) : |a 1 - b 1| ≤ dist a b := by
  exact MobilityMatters.Survey.MutualVisibility.Shared.FlDy.fl_dy a b

theorem ex_v0 (x y : ℝ) : (!₂[x, y] : P) 0 = x := by simp

theorem ex_v1 (x y : ℝ) : (!₂[x, y] : P) 1 = y := by simp

/-- An affine lower bound at both ends of a segment holds along it. -/
theorem ex_seg_lin {p q z : P} (hz : z ∈ segment ℝ p q) (α β c : ℝ)
    (hp : c ≤ α * p 0 + β * p 1) (hq : c ≤ α * q 0 + β * q 1) : c ≤ α * z 0 + β * z 1 :=
  MobilityMatters.Survey.MutualVisibility.Shared.DupExSegLin.seg_lin hz α β c hp hq

theorem ex_sgn (s R : ℝ) (hs : s = 1 ∨ s = -1) (hR : 0 < R) : sgn (s * R) = s := by
  unfold sgn
  rcases hs with rfl | rfl <;> split_ifs <;> linarith

theorem ex_sgn0 : sgn 0 = 0 := by simp [sgn]

/-! ## The centre of `S*` seen by an `expansion` pivot -/

/-- If every seen `vertex` robot is on the circle of centre `(c, p 1)` and radius `ρ`, strictly
above `p`, then `vcX = c` and `vRad = ρ`, or `vcX = p 0` (at most one is seen). -/
theorem ex_vc (p : P) (O : Finset (P × Col)) (c ρ : ℝ)
    (hv : ∀ x ∈ verts O, dist x.1 !₂[c, p 1] = ρ ∧ p 1 < x.1 1) :
    (vcX p O = c ∧ vRad p O = ρ) ∨ vcX p O = p 0 := by
  have hsq : ∀ (u : P) (X : ℝ), dist u !₂[X, p 1] ^ 2 = (u 0 - X) ^ 2 + (u 1 - p 1) ^ 2 := by
    intro u X
    rw [pc_dist_sq, ex_v0, ex_v1]
  have hP : ∀ x ∈ verts O, ∀ z ∈ verts O, dist x.1 !₂[c, p 1] = dist z.1 !₂[c, p 1] :=
    fun x hx z hz => (hv x hx).1.trans (hv z hz).1.symm
  by_cases h : ∃ v ∈ verts O, ∃ w ∈ verts O, v ≠ w
  · obtain ⟨v, hv', w, hw', hvw⟩ := h
    have hx : v.1 0 ≠ w.1 0 := by
      intro hx
      apply hvw
      have hvc : v.2 = cVertex := (Finset.mem_filter.1 hv').2
      have hwc : w.2 = cVertex := (Finset.mem_filter.1 hw').2
      have e1 := hsq v.1 c
      have e2 := hsq w.1 c
      rw [(hv v hv').1, hx] at e1
      rw [(hv w hw').1] at e2
      have h1 := (hv v hv').2
      have h2 := (hv w hw').2
      have hm : (v.1 1 - w.1 1) * (v.1 1 + w.1 1 - 2 * p 1) = 0 := by
        linear_combination e2 - e1
      have hy : v.1 1 = w.1 1 := by
        rcases mul_eq_zero.1 hm with hm | hm
        · linarith
        · linarith
      exact Prod.ext (point_ext hx hy) (hvc.trans hwc.symm)
    have huniq : ∃! X : ℝ, ∀ x ∈ verts O, ∀ z ∈ verts O,
        dist x.1 !₂[X, p 1] = dist z.1 !₂[X, p 1] := by
      refine ⟨c, hP, ?_⟩
      intro X hX
      have h1 := hX v hv' w hw'
      have e1 := hsq v.1 X
      have e2 := hsq w.1 X
      have e3 := hsq v.1 c
      have e4 := hsq w.1 c
      rw [h1] at e1
      rw [hP v hv' w hw'] at e3
      have hm : (X - c) * (v.1 0 - w.1 0) = 0 := by
        linear_combination (e1 - e2 - e3 + e4) / 2
      rcases mul_eq_zero.1 hm with hm | hm
      · linarith
      · exact absurd (by linarith) hx
    have hvc : vcX p O = c := by
      unfold vcX
      rw [dite_eq_left_of_eq_true (eq_true huniq)]
      exact huniq.unique (Classical.choose_spec huniq.exists) hP
    left
    refine ⟨hvc, ?_⟩
    unfold vRad
    rw [dite_eq_left_of_eq_true (eq_true ⟨v, hv'⟩), hvc]
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun x hx => (hv x hx).1.le)
    · calc ρ = dist v.1 !₂[c, p 1] := (hv v hv').1.symm
        _ ≤ _ := Finset.le_sup' (fun x : P × Col => dist x.1 !₂[c, p 1]) hv'
  · right
    unfold vcX
    rw [dite_eq_right_of_eq_false (eq_false ?_)]
    intro hu
    obtain ⟨X, -, hXu⟩ := hu
    have hall : ∀ Z : ℝ, ∀ x ∈ verts O, ∀ z ∈ verts O,
        dist x.1 !₂[Z, p 1] = dist z.1 !₂[Z, p 1] := by
      intro Z x hx z hz
      by_cases hxz : x = z
      · rw [hxz]
      · exact absurd ⟨x, hx, z, hz, hxz⟩ h
    have h1 := hXu (X + 1) (hall (X + 1))
    linarith

/-- **The target of an `expansion` pivot** (rule level): it stays, or it moves to
`(c + s ρ, p 1)` when every seen `vertex` robot in its moving branch is on the circle of centre
`(c, p 1)` and radius `ρ` above it, and `sgn (p 0 - c) = s`. -/
theorem ex_rule (p : P) (O : Finset (P × Col)) (c ρ s : ℝ) (hs : sgn (p 0 - c) = s)
    (hv : ((∃ x ∈ pivs O, x.1 ≠ p ∧ (x.2 = cPemove ∨ x.2 = cExpanded)) ∨
      (TwoPiv O ∧ (∀ x ∈ O, x.2 ≠ cEmove) ∧
        ∀ x ∈ verts O, dist x.1 !₂[cx O, pY O] = 2 * rad O)) →
      ∀ x ∈ verts O, dist x.1 !₂[c, p 1] = ρ ∧ p 1 < x.1 1) :
    (expRule p O).2 = p ∨ (expRule p O).2 = !₂[c + s * ρ, p 1] := by
  unfold expRule
  split_ifs with hA
  · rcases ex_vc p O c ρ (hv hA) with ⟨h1, h2⟩ | h1
    · right
      dsimp only
      rw [h1, h2, hs]
    · left
      dsimp only
      rw [h1, sub_self, ex_sgn0, zero_mul, add_zero]
      exact point_ext (by simp) (by simp)
  · left
    rfl

/-- The values `pxMin`, `pxMax`, `pY` of a view with exactly two pivots. -/
theorem ex_pivs_vals (O : Finset (P × Col)) (pa pb : P) (ca cb : Col)
    (h : pivs O = {(pa, ca), (pb, cb)}) :
    pxMin O = min (pa 0) (pb 0) ∧ pxMax O = max (pa 0) (pb 0) ∧ pY O = max (pa 1) (pb 1) :=
  MobilityMatters.Survey.MutualVisibility.Shared.DupExSegLin.pivs_vals O pa pb ca cb h

/-! ## Rule-level facts -/

theorem ex_bexp (p : P) (O : Finset (P × Col)) : bRule p cExpansion O = expRule p O := by
  simp (config := {decide := true}) only [bRule, ite_true, ite_false]

/-- `pivot`, `free`, `pivot moving` and `expanded` never move the robot at their *Compute*. -/
theorem ex_still_rule (p : P) (col : Col) (O : Finset (P × Col))
    (hc : col = cPivot ∨ (col = cPrefree ∨ col = cFree) ∨ col = cPemove ∨ col = cExpanded) :
    (bRule p col O).2 = p := by
  rcases hc with rfl | (rfl | rfl) | rfl | rfl
  all_goals
    simp (config := {decide := true}) only [bRule, ite_true, ite_false]
  all_goals first
    | rfl
    | (unfold pivotRule; split_ifs <;> rfl)
    | (unfold prefreeRule; split_ifs <;> rfl)
    | (unfold freeRule; split_ifs <;> rfl)
    | (unfold expandedRule; split_ifs <;> rfl)

/-- A `free` or `expanded` output keeps the robot in place (rule level). -/
theorem fe_rule_tgt (p : P) (col : Col) (O : Finset (P × Col))
    (h : ((bRule p col O).1 = cPrefree ∨ (bRule p col O).1 = cFree) ∨ (bRule p col O).1 = cExpanded) : (bRule p col O).2 = p := by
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
theorem fe_grule_tgt {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (col : Col) (O : Finset (P × Col))
    (h : ((gRule σ p col O).1 = cPrefree ∨ (gRule σ p col O).1 = cFree) ∨ (gRule σ p col O).1 = cExpanded) :
    (gRule σ p col O).2 = p := by
  unfold gRule at h ⊢
  rw [fe_rule_tgt _ _ _ h]
  exact Bridge.fb_flip_flip hσ p

/-- The outputs of an `off`/`mid` robot. -/
theorem off_out (p : P) (col : Col) (O : Finset (P × Col)) (hcol : col = cOff ∨ col = cMid) :
    (bRule p col O).1 ∈ ({cOff, cMid, cAlign1, cMv1, cAlign1o} : Finset Col) ∪ candFam ∪ pivFam :=
  MobilityMatters.Survey.MutualVisibility.Shared.DupExSegLin.off_out p col O hcol

/-- `vertex` and `emove` keep the height of the robot. -/
theorem ve_y (p : P) (col : Col) (O : Finset (P × Col)) (hc : col = cVertex ∨ col = cEmove) :
    (bRule p col O).2 1 = p 1 := by
  rcases hc with rfl | rfl
  · simp (config := {decide := true}) only [bRule, ite_true, ite_false]
    unfold vertexRule
    split_ifs <;> simp
  · simp (config := {decide := true}) only [bRule, ite_true, ite_false]

/-! ## Run-level facts -/

/-- **Pending target of a `free`/`expanded` robot**: its position. -/
theorem fe_pending {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) :
    ∀ t l (y : P), ((colAt r t l = cPrefree ∨ colAt r t l = cFree) ∨ colAt r t l = cExpanded) →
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
      exact ih l y (by rw [← hcc]; exact hc) (hp1 ▸ hph)
    · rw [hp1] at hph; cases hph
    · obtain ⟨hcf, σ, hσ, hcn, hpn⟩ := Bridge.compute_gRule inst r d hadm t l a cf he hph0
      have hpos : r.posAt (t + 1) l = r.posAt t l := hc1
      have hc' : ((gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 = cPrefree ∨
          (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 = cFree) ∨
          (gRule σ (cf l).1 (cf l).2 (gviewF cf l)).1 = cExpanded := by
        rw [← hcn]; exact hc
      rw [hpn] at hph
      cases hph
      rw [fe_grule_tgt hσ _ _ _ hc', hcf, hpos]
    · have hcc : colAt r (t + 1) l = colAt r t l := by
        by_contra hne
        rw [hcol hne] at he
        cases he
      rw [hp1] at hph
      cases hph
      have hy := ih l y (by rw [← hcc]; exact hc) hph0
      have hq : q ∈ segment ℝ (r.posAt t l) y := hon
      rw [← hy, segment_same] at hq
      have hpos : r.posAt (t + 1) l = q := hc1
      rw [hpos, Set.mem_singleton_iff.1 hq]
    · rw [hp1] at hph; cases hph

/-- The held target of a `pivot`, `free`, `pivot moving` or `expanded` robot: its position. -/
theorem ex_tgt_looked {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    (t : ℕ) (q : Fin k) (a : PlaneAdv k) (cf : Fin k → P × Col)
    (hph : (r.state t).phase q = .looked a cf)
    (hc : colAt r t q = cPivot ∨ (colAt r t q = cPrefree ∨ colAt r t q = cFree) ∨ colAt r t q = cPemove ∨
      colAt r t q = cExpanded) : tgt r t q = r.posAt t q := by
  obtain ⟨hp, hcol, σ, hσ, ht⟩ := tgt_looked inst r d hadm t q a cf hph
  rw [ht, hcol]
  unfold gRule
  dsimp only
  rw [ex_still_rule _ _ _ hc, Bridge.fb_flip_flip hσ, hp]

/-- The snapshot taken by an idle *Look* at `t` is the configuration at `t`. -/
theorem ex_snap {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (i : Fin k) (hev : r.ev t = .look i) (hidle : (r.state t).phase i = .idle)
    (adv : PlaneAdv k) (cf : Fin k → P × Col)
    (hph : (r.state (t + 1)).phase i = .looked adv cf) :
    cf = fun j => (r.posAt t j, colAt r t j) :=
  MobilityMatters.Survey.MutualVisibility.Shared.LookSnap.look_snap r t i hev hidle adv cf hph

theorem ex_mem {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {t : ℕ}
    {i : Fin k} {σ : ℝ} {w : P × Col}
    (h : w ∈ (gviewF (fun j => (r.posAt t j, colAt r t j)) i).image
      (fun x => (flipX σ x.1, x.2))) :
    ∃ m, w = (flipX σ (r.posAt t m), colAt r t m) := by
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h
  unfold gviewF at hv
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hv
  exact ⟨m, rfl⟩

theorem ex_flip_pt {σ : ℝ} (c y : ℝ) : (!₂[σ * c, y] : P) = flipX σ !₂[c, y] :=
  point_ext (by simp [flip_apply0]) (by simp [flip_apply1])

/-- ***Look*s of an `expansion` pivot** (its move along `L_p` to `S*`, first or following) are safe given the prefix certificate.** -/
theorem look_arr_s1_exp :
    LookSafeS1 (fun c => c = cExpansion) := by
  intro k inst hk hinj hfat r d hadm Y a b hS t i hcert hev hidle hcol0 j hj
  have hcol : colAt r t i = cExpansion := hcol0
  have hjl : ¬ (r.ev t = .look j ∧ (r.state t).phase j = .idle) := by
    intro h
    have h1 := h.1
    rw [hev] at h1
    cases h1
    exact hj rfl
  -- position and target of `i` after the *Look*
  have hpos : r.posAt (t + 1) i = r.posAt t i := by
    rcases si_cases (r.state t) (r.adv t) (r.ev t) i (r.state (t + 1)) rfl with
      ⟨hc, hp⟩ | ⟨-, -, hc, hp⟩ | ⟨he, -⟩ | ⟨y, q, he, -⟩ | ⟨y, he, -⟩
    · exact (si_tgt_congr r t i hc hp).1
    · show ((r.state (t + 1)).conf i).1.1 = ((r.state t).conf i).1.1
      rw [hc]
    · rw [hev] at he; cases he
    · rw [hev] at he; cases he
    · rw [hev] at he; cases he
  have htgt : tgt r (t + 1) i = r.posAt t i ∨ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      tgt r (t + 1) i = flipX σ (expRule (flipX σ (r.posAt t i))
        ((gviewF (fun j => (r.posAt t j, colAt r t j)) i).image
          (fun x => (flipX σ x.1, x.2)))).2 := by
    rcases si_cases (r.state t) (r.adv t) (r.ev t) i (r.state (t + 1)) rfl with
      ⟨hc, hp⟩ | ⟨-, -, hc, hp⟩ | ⟨he, -⟩ | ⟨y, q, he, -⟩ | ⟨y, he, -⟩
    · left
      rw [(si_tgt_congr r t i hc hp).2]
      simp [tgt, hidle]
    · right
      have hcl : colAt r (t + 1) i = colAt r t i := by
        show ((r.state (t + 1)).conf i).1.2 = ((r.state t).conf i).1.2
        rw [hc]
      obtain ⟨hp1, hc1, σ, hσ, htg⟩ := tgt_looked inst r d hadm (t + 1) i _ _ hp
      rw [hp1, hc1, hpos, hcl, ex_snap r t i hev hidle _ _ hp] at htg
      refine ⟨σ, hσ, ?_⟩
      rw [htg, hcol]
      unfold gRule
      dsimp only
      rw [ex_bexp]
    · rw [hev] at he; cases he
    · rw [hev] at he; cases he
    · rw [hev] at he; cases he
  rcases (hcert t le_rfl).2.2 with ⟨hG, -⟩ | hpost
  · -- before the first ready time no robot shows `expansion`
    exfalso
    by_cases hab : i = a ∨ i = b
    · rcases ((hG i).2 hab) with ⟨hc | hc, -⟩ | ⟨hc, -⟩ | ⟨hc | hc | hc, -⟩ <;>
        (rw [hcol] at hc; exact absurd hc (by decide))
    · push Not at hab
      rcases ((hG i).1 hab.1 hab.2).1 with hc | hc <;>
        (rw [hcol] at hc; exact absurd hc (by decide))
  obtain ⟨x, y, t₀, hxy, ht0, ⟨-, hwin⟩, harr⟩ := hpost
  have hW := hwin t ht0 le_rfl
  obtain ⟨hRW, hA⟩ := harr t ht0 le_rfl
  obtain ⟨-, hPiv, hRest, hDodge, hExp, -, -⟩ := hA
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hHeld, hND, -, hVH⟩ := hW
  have hxy' : x ≠ y := hRW.1.1
  have hent := (hcert t le_rfl).2.1
  have hpf : ∀ m, colAt r t m ∈ pivFam → m = x ∨ m = y := by
    intro m hm
    by_contra hc
    push Not at hc
    apply hent t le_rfl m _ (Finset.mem_union_right _ hm)
    rw [← hxy]
    simp [hc.1, hc.2]
  have hix : i = x ∨ i = y := hpf i (by rw [hcol]; decide)
  have hexp : colAt r t x ∈ expFam ∨ colAt r t y ∈ expFam := by
    rcases hix with h | h
    · left; rw [← h, hcol]; decide
    · right; rw [← h, hcol]; decide
  obtain ⟨cx0, R0, e, hR0, he, hpv, -, hc3, -, -⟩ := hExp hexp
  obtain ⟨q, ep, hqi, hep, hsel⟩ : ∃ q ep, q ≠ i ∧ (ep = 1 ∨ ep = -1) ∧
      ((i = x ∧ q = y ∧ ep = e) ∨ (i = y ∧ q = x ∧ ep = -e)) := by
    rcases hix with h | h
    · exact ⟨y, e, fun h' => hxy' (h.symm.trans h'.symm), he, Or.inl ⟨h, rfl, rfl⟩⟩
    · exact ⟨x, -e, fun h' => hxy' (h'.trans h), by rcases he with rfl | rfl <;> norm_num,
        Or.inr ⟨h, rfl, rfl⟩⟩
  have hpi := hpv i q ep (by
    rcases hsel with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h1, h2, h3⟩)
  have hpq := hpv q i (-ep) (by
    rcases hsel with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h2, h1, by rw [h3]⟩
    · exact Or.inl ⟨h2, h1, by rw [h3, neg_neg]⟩)
  have hpiq : ∀ m, colAt r t m ∈ pivFam → m = i ∨ m = q := by
    intro m hm
    rcases hpf m hm with h | h <;> rcases hsel with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · left; rw [h, h1]
    · right; rw [h, h2]
    · right; rw [h, h2]
    · left; rw [h, h1]
  have hyi : r.posAt t i 1 = (lpY r x t₀) := by
    rcases hsel with ⟨h1, -, -⟩ | ⟨h1, -, -⟩
    · rw [h1]; exact hPiv.2.2.1
    · rw [h1]; exact hPiv.2.2.2.1
  have hyq : r.posAt t q 1 = (lpY r x t₀) ∧ tgt r t q 1 = (lpY r x t₀) := by
    rcases hsel with ⟨-, h2, -⟩ | ⟨-, h2, -⟩
    · rw [h2]; exact ⟨hPiv.2.2.2.1, hPiv.2.2.2.2.2.2.2⟩
    · rw [h2]; exact ⟨hPiv.2.2.1, hPiv.2.2.2.2.2.2.1⟩
  have hqpf : colAt r t q ∈ pivFam := by
    rcases hsel with ⟨-, h2, -⟩ | ⟨-, h2, -⟩
    · rw [h2]; exact hPiv.2.1
    · rw [h2]; exact hPiv.1
  have hpi0 : r.posAt t i 0 = cx0 + ep * R0 := by
    have h := (hpi.2.2.1 hcol).1
    rcases hep with rfl | rfl <;> linarith
  have hR0p : (0 : ℝ) < R0 := by linarith
  -- clause 3 of `ExpPart` once the other pivot has moved
  have hv2 : (colAt r t q = cPemove ∨ colAt r t q = cExpanded) →
      ∀ l, colAt r t l = cVertex → dist (r.posAt t l) !₂[cx0, (lpY r x t₀)] = 2 * R0 := by
    intro hq
    apply (hc3 _).1
    rcases hq with hq | hq
    · rcases hsel with ⟨-, h2, -⟩ | ⟨-, h2, -⟩
      · right; right; right; rw [← h2]; exact hq
      · right; right; left; rw [← h2]; exact hq
    · have h2 := hpq.2.2.2.2.1 hq
      rcases hsel with ⟨-, hq2, he2⟩ | ⟨-, hq2, he2⟩
      · right; left; rw [← hq2, ← he2]; exact h2
      · left; rw [he2, neg_neg] at h2; rw [← hq2]; exact h2
  -- the new reservation of `i`
  have hT : R0 ≤ ep * (tgt r (t + 1) i 0 - cx0) ∧ tgt r (t + 1) i 1 = (lpY r x t₀) := by
    rcases htgt with h | ⟨σ, hσ, h⟩
    · rw [h, hpi0, hyi]
      constructor
      · rcases hep with rfl | rfl <;> linarith
      · rfl
    · have hs' : σ * ep = 1 ∨ σ * ep = -1 := by
        rcases hσ with rfl | rfl <;> rcases hep with rfl | rfl <;> norm_num
      have hp1 : (flipX σ (r.posAt t i)) 1 = (lpY r x t₀) := by rw [flip_apply1, hyi]
      have hkey := ex_rule (flipX σ (r.posAt t i))
        ((gviewF (fun j => (r.posAt t j, colAt r t j)) i).image (fun x => (flipX σ x.1, x.2)))
        (σ * cx0) (2 * R0) (σ * ep) (by
          rw [flip_apply0, hpi0]
          have : σ * (cx0 + ep * R0) - σ * cx0 = (σ * ep) * R0 := by ring
          rw [this]
          exact ex_sgn _ _ hs' hR0p) (by
          intro hAB v hv
          rw [hp1]
          obtain ⟨hvO, hvc⟩ := Finset.mem_filter.1 hv
          obtain ⟨m, rfl⟩ := ex_mem hvO
          have hmc : colAt r t m = cVertex := hvc
          refine ⟨?_, ?_⟩
          · by_cases hq : colAt r t q = cPemove ∨ colAt r t q = cExpanded
            · dsimp only
              rw [ex_flip_pt, flip_dist hσ]
              exact hv2 hq m hmc
            · rcases hAB with ⟨w, hw, hwne, hwc⟩ | ⟨hTwo, -, hvd⟩
              · exfalso
                obtain ⟨hwO, hwp⟩ := Finset.mem_filter.1 hw
                obtain ⟨m', rfl⟩ := ex_mem hwO
                rcases hpiq m' hwp with rfl | rfl
                · exact hwne rfl
                · exact hq hwc
              · -- the other pivot is at `R0` on its side
                have hqR : -ep * (r.posAt t q 0 - cx0) = R0 := by
                  have hcls : ∀ c : Col, c ∈ pivFam → c ≠ cPemove → c ≠ cExpanded →
                      c = cExpansion ∨ c = cPivot ∨ (c = cPrefree ∨ c = cFree) := by decide
                  push Not at hq
                  rcases hcls _ hqpf hq.1 hq.2 with h' | h' | h'
                  · exact (hpq.2.2.1 h').1
                  · rcases hpq.2.2.2.2.2 (Or.inl h') with ⟨h'', -⟩ | ⟨-, h''⟩
                    · exact h''
                    · rw [hcol] at h''; exact absurd h'' (by decide)
                  · rcases hpq.2.2.2.2.2 (Or.inr h') with ⟨h'', -⟩ | ⟨-, h''⟩
                    · exact h''
                    · rw [hcol] at h''; exact absurd h'' (by decide)
                have hq0 : r.posAt t q 0 = cx0 - ep * R0 := by
                  rcases hep with rfl | rfl <;> linarith
                have hsub : pivs ((gviewF (fun j => (r.posAt t j, colAt r t j)) i).image
                    (fun x => (flipX σ x.1, x.2))) ⊆
                    {(flipX σ (r.posAt t i), cExpansion), (flipX σ (r.posAt t q), colAt r t q)} := by
                  intro w hw
                  obtain ⟨hwO, hwp⟩ := Finset.mem_filter.1 hw
                  obtain ⟨m', rfl⟩ := ex_mem hwO
                  rcases hpiq m' hwp with rfl | rfl
                  · rw [hcol]; exact Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                have hpv' := Finset.eq_of_subset_of_card_le hsub (by
                  rw [hTwo.1]
                  exact (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton]))
                obtain ⟨hmin, hmax, hpY⟩ := ex_pivs_vals _ _ _ _ _ hpv'
                have ha : (flipX σ (r.posAt t i)) 0 = σ * cx0 + σ * ep * R0 := by
                  rw [flip_apply0, hpi0]; ring
                have hb : (flipX σ (r.posAt t q)) 0 = σ * cx0 - σ * ep * R0 := by
                  rw [flip_apply0, hq0]; ring
                have hcxv : cx ((gviewF (fun j => (r.posAt t j, colAt r t j)) i).image
                    (fun x => (flipX σ x.1, x.2))) = σ * cx0 := by
                  unfold cx
                  rw [hmin, hmax, min_add_max, ha, hb]
                  ring
                have hradv : rad ((gviewF (fun j => (r.posAt t j, colAt r t j)) i).image
                    (fun x => (flipX σ x.1, x.2))) = R0 := by
                  unfold rad
                  rw [hmax, hmin, ha, hb]
                  rcases hs' with h' | h' <;> rw [h']
                  · rw [max_eq_left (by linarith), min_eq_right (by linarith)]; ring
                  · rw [max_eq_right (by linarith), min_eq_left (by linarith)]; ring
                have hpYv : pY ((gviewF (fun j => (r.posAt t j, colAt r t j)) i).image
                    (fun x => (flipX σ x.1, x.2))) = (lpY r x t₀) := by
                  rw [hpY, flip_apply1, flip_apply1, hyi, hyq.1, max_self]
                have h' := hvd _ hv
                rw [hcxv, hpYv, hradv] at h'
                exact h'
          · dsimp only
            rw [flip_apply1]
            have := (hVH.1 m (by rw [hmc]; decide)).1
            linarith)
      rw [h]
      rcases hkey with hk | hk
      · rw [hk, Bridge.fb_flip_flip hσ, hpi0, hyi]
        constructor
        · rcases hep with rfl | rfl <;> linarith
        · rfl
      · rw [hk]
        refine ⟨?_, by simp [flip_apply1, hyi]⟩
        rw [flip_apply0, ex_v0]
        have hσσ := sq_sigma hσ
        have hee := sq_sigma hep
        have : ep * (σ * (σ * cx0 + σ * ep * (2 * R0)) - cx0) = 2 * R0 := by
          linear_combination (ep * cx0 + 2 * R0 * ep * ep) * hσσ + 2 * R0 * hee
        linarith
  have hTi : ∀ u ∈ res r (t + 1) i, R0 ≤ ep * (u 0 - cx0) ∧ u 1 = (lpY r x t₀) := by
    intro u hu
    have hu' : u ∈ segment ℝ (r.posAt t i) (tgt r (t + 1) i) := by
      rw [← hpos]; exact hu
    have h1 := ex_seg_lin hu' 0 1 (lpY r x t₀) (by linarith [hyi]) (by linarith [hT.2])
    have h2 := ex_seg_lin hu' 0 (-1) (-(lpY r x t₀)) (by linarith [hyi]) (by linarith [hT.2])
    have h3 := ex_seg_lin hu' ep 0 (R0 + ep * cx0)
      (by rw [hpi0]; rcases hep with rfl | rfl <;> linarith) (by have := hT.1; linarith)
    exact ⟨by linarith, by linarith⟩
  -- the reservation of `j` at `t`
  have hjres : ∀ z ∈ res r t j, (z 1 + 5 < (lpY r x t₀) ∨ (lpY r x t₀) + 3 ≤ z 1) ∨
      (z 1 = (lpY r x t₀) ∧ R0 ≤ -ep * (z 0 - cx0)) := by
    intro z hz
    have hz' : z ∈ segment ℝ (r.posAt t j) (tgt r t j) := hz
    by_cases hjq : j = q
    · subst hjq
      right
      have hq1 : R0 ≤ -ep * (r.posAt t j 0 - cx0) := hpq.1
      have hq2 : R0 ≤ -ep * (tgt r t j 0 - cx0) := by
        have hcls : ∀ c : Col, c ∈ pivFam → c = cExpansion ∨ c = cPemove ∨
            (c = cPivot ∨ (c = cPrefree ∨ c = cFree) ∨ c = cExpanded) := by decide
        rcases hcls _ hqpf with h' | h' | h'
        · rcases (hpq.2.2.1 h').2 with h'' | h'' <;> linarith
        · cases hph : (r.state t).phase j with
          | idle =>
            have : tgt r t j = r.posAt t j := by simp [tgt, hph]
            rw [this]; exact hq1
          | looked a' cf =>
            rw [ex_tgt_looked inst r d hadm t j a' cf hph (Or.inr (Or.inr (Or.inl h')))]
            exact hq1
          | moving y' =>
            have : tgt r t j = y' := by unfold tgt; rw [hph]
            rw [this, (hpq.2.2.2.1 h').1 y' hph, ex_v0]
            have hee := sq_sigma hep
            have : -ep * (cx0 + -ep * (2 * R0) - cx0) = 2 * R0 := by
              linear_combination 2 * R0 * hee
            linarith
        · cases hph : (r.state t).phase j with
          | idle =>
            have : tgt r t j = r.posAt t j := by simp [tgt, hph]
            rw [this]; exact hq1
          | looked a' cf =>
            rw [ex_tgt_looked inst r d hadm t j a' cf hph (by
              rcases h' with h' | h' | h'
              · exact Or.inl h'
              · exact Or.inr (Or.inl h')
              · exact Or.inr (Or.inr (Or.inr h')))]
            exact hq1
          | moving y' =>
            have : tgt r t j = y' := by unfold tgt; rw [hph]
            rw [this]
            rcases h' with h' | h' | h'
            · rw [piv_pending inst r d hadm t j y' h' hph]; exact hq1
            · rw [fe_pending inst r d hadm t j y' (Or.inl h') hph]; exact hq1
            · rw [fe_pending inst r d hadm t j y' (Or.inr h') hph]; exact hq1
      have h1 := ex_seg_lin hz' 0 1 (lpY r x t₀) (by linarith [hyq.1]) (by linarith [hyq.2])
      have h2 := ex_seg_lin hz' 0 (-1) (-(lpY r x t₀)) (by linarith [hyq.1]) (by linarith [hyq.2])
      have h3 := ex_seg_lin hz' (-ep) 0 (R0 - ep * cx0) (by linarith) (by linarith)
      exact ⟨by linarith, by linarith⟩
    · left
      have hjx : j ≠ x := by
        intro h
        rcases hsel with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
        · exact hj (h.trans h1.symm)
        · exact hjq (h.trans h2.symm)
      have hjy : j ≠ y := by
        intro h
        rcases hsel with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
        · exact hjq (h.trans h2.symm)
        · exact hj (h.trans h1.symm)
      have hcls2 : ∀ c : Col, c ∈ restFam → c ∉ dodgeFam →
          (c = cOff ∨ c = cMid) ∨ (c = cVertex ∨ c = cEmove) := by decide
      rcases hcls2 _ (hRest.1 j hjx hjy) (hND hexp j).1 with hom | hve
      · -- an `off`/`mid` robot stays more than `5` below `L_p`
        have hlow : r.posAt t j 1 + 5 < (lpY r x t₀) := by
          rcases hDodge.1 j hom with h' | ⟨h', -⟩ <;> linarith
        have htj : tgt r t j = r.posAt t j := by
          cases hph : (r.state t).phase j with
          | idle => simp [tgt, hph]
          | moving y' =>
            have : tgt r t j = y' := by unfold tgt; rw [hph]
            rw [this]; exact offmid_pending inst r d hadm t j y' hom hph
          | looked a' cf =>
            obtain ⟨hp1, hc1, σ', hσ', ht⟩ := tgt_looked inst r d hadm t j a' cf hph
            have h1 := hHeld j a' cf hph hom σ' hσ'
            have h2 := (hND hexp j).2 a' cf hph hom σ' hσ'
            have h3 : (gRule σ' (cf j).1 (cf j).2 (gviewF cf j)).1 ∈
                ({cOff, cMid, cAlign1, cMv1, cAlign1o} : Finset Col) ∪ candFam ∪ pivFam :=
              off_out _ _ _ (by rw [hc1]; exact hom)
            have hcls : ∀ c : Col, c ∈ ({cOff, cMid, cAlign1, cMv1, cAlign1o} : Finset Col) ∪ candFam ∪ pivFam →
                c ∉ candFam ∪ pivFam → c ∉ ({cAlign1, cMv1, cAlign1o} : Finset Col) →
                c = cOff ∨ c = cMid := by decide
            rw [ht, offmid_grule_tgt hσ' _ _ _ (hcls _ h3 h1 h2), hp1]
        rw [htj, segment_same, Set.mem_singleton_iff] at hz'
        rw [hz']
        exact Or.inl hlow
      · -- a `vertex`/`emove` reservation stays at least `3` above `L_p`
        have hmem : colAt r t j ∈ ({cVertex, cEmove} : Finset Col) := by
          rcases hve with h' | h' <;> rw [h'] <;> decide
        obtain ⟨hhi, hmv⟩ := hVH.1 j hmem
        have htj : (lpY r x t₀) + 3 ≤ tgt r t j 1 := by
          cases hph : (r.state t).phase j with
          | idle =>
            have : tgt r t j = r.posAt t j := by simp [tgt, hph]
            rw [this]; exact hhi
          | moving y' =>
            have : tgt r t j = y' := by unfold tgt; rw [hph]
            rw [this]; exact hmv y' hph
          | looked a' cf =>
            obtain ⟨hp1, hc1, σ', hσ', ht⟩ := tgt_looked inst r d hadm t j a' cf hph
            rw [ht]
            unfold gRule
            dsimp only
            rw [flip_apply1, ve_y _ _ _ (by rw [hc1]; exact hve), flip_apply1, hp1]
            exact hhi
        have := ex_seg_lin hz' 0 1 ((lpY r x t₀) + 3) (by linarith) (by linarith)
        right
        linarith
  -- separation
  intro u hu z hz
  have hz' := (si_res_step r t j hjl).1 hz
  obtain ⟨hu0, hu1⟩ := hTi u hu
  have hd : 2 < dist u z := by
    rcases hjres z hz' with (h | h) | ⟨h1, h2⟩
    · have := ex_abs_y u z
      have := le_abs_self (u 1 - z 1)
      linarith
    · have := ex_abs_y u z
      have := neg_abs_le (u 1 - z 1)
      linarith
    · have hx := pc_abs_x u z
      have : 2 * R0 ≤ |u 0 - z 0| := by
        rcases hep with rfl | rfl
        · have := le_abs_self (u 0 - z 0); linarith
        · have := neg_abs_le (u 0 - z 0); linarith
      linarith
  exact ⟨hd.le, Or.inr hd⟩

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLookS1Exp
