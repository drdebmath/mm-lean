module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertS2Step
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertS2Cut
public import MobilityMatters.Survey.MutualVisibility.Shared.DupLdSeg
public import MobilityMatters.Survey.MutualVisibility.Shared.HmGlob

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertS2LookPreLead (piece of #3820)

**Leader moves.** A pre-ready idle *Look* of `j ∈ {i, b}` showing `vertical move` or
`horizontal move` keeps its new reservation separated from every other one.  (The assembly gets
`j ∈ {i, b}` from `Entrants`.)  Hint: the S1 analogue is `PhaseCertLookS1Lead.lead_sep`
(generic in the side, the end and the other end).

Common hypotheses (those of `PhaseCertS2LookPre.look_pre_off` / `look_pre_lead`): an admitted run
from a legal start of case S2 (`i` the unique robot of the topmost start line), the second pivot
`b ≠ i` chosen by the run as the robot with the first entering idle *Look* among the robots other
than `i` (`hfirst`), the prefix certificate up to `t` (`hP`) and `t` before the first ready time
(`hpre`).  Usable sorry-free facts (import closure `PhaseCertS2Step` = 58 files, so a leaf
importing only it and small leaves stays within 60): `S2Pre` on the prefix (`PostQ` is excluded
by `readyS1_of_readyW`), `PhaseCertS2Step.s2_q_all` (the prefix invariant `SQ`),
`PhaseCertS2Step.s2_notwo`, `Entrants r {i, b} t` from `hP`.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.2 case S2 before the first ready time (S2 *Look* pieces) | `lead_pre` | PROVED |
| (helper) a robot other than `i`, `b` keeps its target at its start (uses `hno`) | `lp_rest_tgt` | PROVED |
| (helper) an `off` robot `b` keeps its target at its start while `i ∉ qFam` | `lp_boff` | PROVED |
| (helper) the `14` gap of `PhaseCertS2Cut.s2_gap` at any time `b` shows `horizontal move`/`align move`/`pivot` | `lp_gap` | PROVED |
| (helper) a horizontal move away from a robot keeps distance more than `2` | `lp_geom`, `lp_geom_eq` | PROVED |
| (helper) applications of `Shared.DupLdSeg` | `lp_seg`, `lp_far0`, `lp_far1`, `lp_sep_of_clear`, `lp_new`, `lp_hm_move`, `lp_vm_y` | PROVED |
| (helper) `horizontal move` goes only up to a higher seen `pivot` (application of `Shared.hm_glob`) | `lp_hm_glob` | PROVED |

Proof.  The robot `j` is more than `8` above `start i` (`SQ`) and its new target is not lower
(`vertical move`: same height; `horizontal move`: `q_height`).  A robot other than `i`, `b` sits at
its start, at most at `start i`, with its target there (`lp_rest_tgt`, from `hno`).
* `j = i` showing `vertical move`: `b` shows `off` (`vertical move` gives `i` = `pivot` by
  `cut_w`; `horizontal move`/`align move`/`pivot` gives an earlier `pivot` of `i` by `lp_gap`, and
  `qFam` is closed, `q_stay`), so `b` and its target are at its start (`lp_boff`), lower.
* `j = b` showing `vertical move`: `i` shows `pivot` (`cut_w`) and is still; both are more than `2`
  above every other robot, so `b` sees `i` (`al_sight`) and its horizontal move is directed away
  from `i` (`g_end_dir` with `Inward` at height `start i + 1`), or `i` is vertically aligned.
* `horizontal move`: the robot moves only up to a higher seen `pivot` (`lp_hm_glob`), which is the
  other leader, still, at least `14` aside (`lp_gap`, `cut_xw_final`).
Imports: `PhaseCertificateCore`, `PhaseCertS2Step`, `PhaseCertS2Cut`, `Shared.DupLdSeg`.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertS2LookPreLead

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-! ## Helpers (all but `lp_hm_glob` are thin applications of `Shared.DupLdSeg`) -/

theorem lp_seg {p T z : P} (hz : z ∈ segment ℝ p T) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ z 0 = p 0 + θ * (T 0 - p 0) ∧ z 1 = p 1 + θ * (T 1 - p 1) ∧
      (z ≠ p → 0 < θ) :=
  MobilityMatters.Survey.MutualVisibility.Shared.ld_seg hz

theorem lp_far0 {z q : P} (h : 2 < |z 0 - q 0|) : 2 < dist z q :=
  MobilityMatters.Survey.MutualVisibility.Shared.ld_far0 h

theorem lp_far1 {z q : P} (h : 2 < |z 1 - q 1|) : 2 < dist z q :=
  MobilityMatters.Survey.MutualVisibility.Shared.ld_far1 h

/-- A *Look* of an idle robot `i` keeps `i` and `j` separated once every point of the new
reservation of `i` other than its position is more than `2` from the old reservation of `j`. -/
theorem lp_sep_of_clear {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (t : ℕ) (i j : Fin k) (hji : j ≠ i) (hev : r.ev t = .look i)
    (hidle : (r.state t).phase i = .idle) (hinv : Inv r t)
    (hcl : ∀ z ∈ res r (t + 1) i, z ≠ r.posAt t i → ∀ q ∈ res r t j, 2 < dist z q) :
    SepAt r (t + 1) i j :=
  MobilityMatters.Survey.MutualVisibility.Shared.ld_sep_of_clear r t i j hji hev hidle hinv hcl

/-- The new position and target of a robot after its idle *Look*. -/
theorem lp_new {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (i : Fin k)
    (hev : r.ev t = .look i) (hidle : (r.state t).phase i = .idle) :
    r.posAt (t + 1) i = r.posAt t i ∧ (tgt r (t + 1) i = r.posAt t i ∨
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        tgt r (t + 1) i = (gRule σ (r.posAt t i) (colAt r t i) (viewAt r t i)).2) :=
  MobilityMatters.Survey.MutualVisibility.Shared.ld_new inst r d hadm t i hev hidle

/-- `horizontal move` moves only towards a higher seen `pivot`. -/
theorem lp_hm_move (p : P) (O : Finset (P × Col)) (h : (hmoveRule p O).2 ≠ p) :
    ∃ x ∈ oth p O, x.2 = cPivot ∧ p 1 < x.1 1 :=
  MobilityMatters.Survey.MutualVisibility.Shared.ld_hm_move p O h

/-- The same in global coordinates. -/
theorem lp_hm_glob {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (V : Finset (P × Col))
    (h : (gRule σ p cHmove V).2 ≠ p) : ∃ x ∈ oth p V, x.2 = cPivot ∧ p 1 < x.1 1 :=
  MobilityMatters.Survey.MutualVisibility.Shared.hm_glob hσ p V h

/-- `vertical move` keeps the height. -/
theorem lp_vm_y (σ : ℝ) (p : P) (V : Finset (P × Col)) : (gRule σ p cVmove V).2 1 = p 1 :=
  MobilityMatters.Survey.MutualVisibility.Shared.ld_vm_y σ p V

/-! ## Geometry of a horizontal move -/

/-- A horizontal move away (side `e`) from a robot `q` not on the side `e` of `p`. -/
theorem lp_geom {p T q z : P} {e θ : ℝ} (he : e = 1 ∨ e = -1) (hT1 : T 1 = p 1)
    (hdir : 0 ≤ e * (T 0 - p 0)) (hq : e * (q 0 - p 0) ≤ 0) (hsep : 2 ≤ dist p q)
    (hθ0 : 0 ≤ θ) (hz0 : z 0 = p 0 + θ * (T 0 - p 0)) (hz1 : z 1 = p 1 + θ * (T 1 - p 1))
    (hzp : z ≠ p) : 2 < dist z q := by
  have hz1' : z 1 = p 1 := by rw [hz1, hT1]; ring
  have e2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have hc : 0 ≤ e * (z 0 - p 0) := by
    have h : e * (z 0 - p 0) = θ * (e * (T 0 - p 0)) := by rw [hz0]; ring
    rw [h]; exact mul_nonneg hθ0 hdir
  have hc' : 0 < e * (z 0 - p 0) := by
    rcases lt_or_eq_of_le hc with h | h
    · exact h
    · exfalso
      apply hzp
      apply point_ext _ hz1'
      have h2 : z 0 - p 0 = e * (e * (z 0 - p 0)) := by rw [← mul_assoc, e2, one_mul]
      rw [← h, mul_zero] at h2
      linarith
  have hA : 0 ≤ e * (p 0 - q 0) := by
    linarith [show e * (p 0 - q 0) = -(e * (q 0 - p 0)) by ring]
  have k1 : (z 0 - q 0) ^ 2 = (e * (z 0 - p 0) + e * (p 0 - q 0)) ^ 2 := by
    have h : (e * (z 0 - p 0) + e * (p 0 - q 0)) ^ 2 = (e * e) * (z 0 - q 0) ^ 2 := by ring
    rw [h, e2, one_mul]
  have k2 : (p 0 - q 0) ^ 2 = (e * (p 0 - q 0)) ^ 2 := by
    have h : (e * (p 0 - q 0)) ^ 2 = (e * e) * (p 0 - q 0) ^ 2 := by ring
    rw [h, e2, one_mul]
  have hsq : (p 0 - q 0) ^ 2 < (z 0 - q 0) ^ 2 := by
    rw [k1, k2]; nlinarith [mul_pos hc' hc', mul_nonneg hc'.le hA]
  have hd1 := pc_dist_sq z q
  have hd2 := pc_dist_sq p q
  rw [hz1'] at hd1
  have h4 : 4 ≤ dist p q ^ 2 := by nlinarith [dist_nonneg (x := p) (y := q)]
  have h5 : 4 < dist z q ^ 2 := by linarith
  by_contra hcon
  push Not at hcon
  nlinarith [dist_nonneg (x := z) (y := q)]

/-- A horizontal move from a point vertically aligned with `q`. -/
theorem lp_geom_eq {p T q z : P} {θ : ℝ} (hT1 : T 1 = p 1) (hq0 : q 0 = p 0)
    (hsep : 2 ≤ dist p q) (hz1 : z 1 = p 1 + θ * (T 1 - p 1)) (hzp : z ≠ p) :
    2 < dist z q := by
  have hz1' : z 1 = p 1 := by rw [hz1, hT1]; ring
  have hz0p : z 0 - p 0 ≠ 0 := fun h => hzp (point_ext (by linarith) hz1')
  have hpos : 0 < (z 0 - p 0) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hz0p))
  have hd1 := pc_dist_sq z q
  have hd2 := pc_dist_sq p q
  rw [hz1', hq0] at hd1
  rw [hq0] at hd2
  have hpq : (p 1 - q 1) ^ 2 = dist p q ^ 2 := by rw [hd2]; ring
  have h4 : 4 ≤ dist p q ^ 2 := by nlinarith [dist_nonneg (x := p) (y := q)]
  have h5 : 4 < dist z q ^ 2 := by linarith
  by_contra hcon
  push Not at hcon
  nlinarith [dist_nonneg (x := z) (y := q)]

/-! ## Run facts of case S2 before the first ready time -/

/-- **A robot other than `i`, `b` keeps its target at its start** (with `NoEntryRule`): idle or
moving to its start by `S2Pre`; holding a snapshot, its `off`/`mid` rule does not enter
`candFam ∪ pivFam` (`hno`), so it stays (`select_quiet`, no two pivots by `s2_notwo`). -/
theorem lp_rest_tgt {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (i b : Fin k)
    (htop : ∀ l, l ≠ i → inst.start l 1 < inst.start i 1) (t : ℕ)
    (hS2 : ∀ s ≤ t, S2Pre inst r i b s) (hQ : ∀ s ≤ t, PhaseCertS2Step.SQ inst r i b s)
    (hnr : ∀ s ≤ t, ¬ ReadyS1 r s) (hno : NoEntryRule r {i, b} t)
    (l : Fin k) (hli : l ≠ i) (hlb : l ≠ b) :
    tgt r t l = inst.start l := by
  have hN := hS2 t le_rfl l hli hlb
  rcases hph : (r.state t).phase l with _ | ⟨adv', cf'⟩ | y
  · unfold tgt; rw [hph]; exact hN.2.1
  · obtain ⟨m, hmt, hevm, hidm, -, hcfm, hcolm, -⟩ :=
      snap_prefix r (fun _ => True) t l adv' cf' (fun _ _ => trivial) hph
    obtain ⟨-, -, σ', hσ', htg⟩ := tgt_looked inst r d hadm t l adv' cf' hph
    subst hcfm
    have htg' : tgt r t l = (gRule σ' (r.posAt m l) (colAt r m l) (viewAt r m l)).2 := htg
    have hcm : colAt r m l = cOff ∨ colAt r m l = cMid := by rw [← hcolm]; exact hN.1
    have hpm : r.posAt m l = inst.start l := (hS2 m hmt.le l hli hlb).2.1
    have hlnot : l ∉ ({i, b} : Finset (Fin k)) := by simp [hli, hlb]
    have hcl : colAt r m l ∉ candFam ∪ pivFam := by
      rcases hcm with h | h <;> rw [h] <;> decide
    have hout := hno m hmt.le l hlnot hevm hidm hcl σ' hσ'
    have hnt := PhaseCertS2Step.s2_notwo htop (hQ m hmt.le) (hS2 m hmt.le) (hnr m hmt.le) l σ'
    have h2 : ¬ (TwoPiv (flipO σ' (viewAt r m l)) ∧
        (flipX σ' (r.posAt m l)) 1 < pY (flipO σ' (viewAt r m l))) := fun h => hnt h.1
    have hout' : (bRule (flipX σ' (r.posAt m l)) (colAt r m l) (flipO σ' (viewAt r m l))).1 ∉
        candFam ∪ pivFam := hout
    have key := (select_quiet _ _ _ hcm h2 hout').1
    rw [htg', gRule_eq]
    show flipX σ' (bRule (flipX σ' (r.posAt m l)) (colAt r m l) (flipO σ' (viewAt r m l))).2 =
      inst.start l
    rw [key, Bridge.fb_flip_flip hσ', hpm]
  · unfold tgt; rw [hph]; exact hN.2.2 y hph

/-- **An `off` robot `b` keeps its target at its start while `i` is outside `qFam`**: its rule
stays put, or it is branch 4 of `selectRule` (a `pivot` seen above it, necessarily `i`, which then
stays in `qFam` by `q_stay`); branch 3 is excluded since `i` is above `b` (`s2_above_ne`). -/
theorem lp_boff {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (i b : Fin k)
    (htop : ∀ l, l ≠ i → inst.start l 1 < inst.start i 1) (hbi : b ≠ i) (t : ℕ)
    (hS2 : ∀ s ≤ t, S2Pre inst r i b s) (hQ : ∀ s ≤ t, PhaseCertS2Step.SQ inst r i b s)
    (hnr : ∀ s ≤ t, ¬ ReadyS1 r s)
    (hsep : ∀ s ≤ t, ∀ x y : Fin k, x ≠ y → 2 ≤ dist (r.posAt s x) (r.posAt s y))
    (hoff : colAt r t b = cOff) (hiq : colAt r t i ∉ qFam) :
    r.posAt t b = inst.start b ∧ tgt r t b = inst.start b := by
  obtain ⟨hpb, hmb⟩ := ((hQ t le_rfl) b).2.2.2.1 (Or.inr rfl) (Or.inl hoff)
  refine ⟨hpb, ?_⟩
  rcases hph : (r.state t).phase b with _ | ⟨adv', cf'⟩ | y
  · unfold tgt; rw [hph]; exact hpb
  · obtain ⟨m, hmt, hevm, hidm, -, hcfm, hcolm, -⟩ :=
      snap_prefix r (fun _ => True) t b adv' cf' (fun _ _ => trivial) hph
    obtain ⟨-, -, σ', hσ', htg⟩ := tgt_looked inst r d hadm t b adv' cf' hph
    subst hcfm
    have htg' : tgt r t b = (gRule σ' (r.posAt m b) (colAt r m b) (viewAt r m b)).2 := htg
    have hcm : colAt r m b = cOff := by rw [← hcolm]; exact hoff
    have hQm := hQ m hmt.le
    have hT := PhaseCertS2Step.s2_notwo htop hQm (hS2 m hmt.le) (hnr m hmt.le) b σ'
    rcases (PhaseCertS2Step.s2_low htop hbi hQm (hS2 m hmt.le) (hsep m hmt.le) b σ' hσ' hT
        (Or.inl hcm)).1 with ⟨-, h2⟩ | ⟨hv, -⟩
    · rw [htg', h2]
      exact ((hQm b).2.2.2.1 (Or.inr rfl) (Or.inl hcm)).1
    · exfalso
      rw [PhaseCertS1Step.p1_g1, hcm, PhaseCertS1Step.p1_b_off _ _ _ (Or.inl rfl) hT] at hv
      rcases PhaseCertS2Step.s2_sel (flipX σ' (r.posAt m b))
          ((viewAt r m b).image fun x : P × Col => (flipX σ' x.1, x.2)) with
        e | ⟨e, -⟩ | ⟨hab, -⟩ | ⟨hab, hall, -⟩
      · rw [e] at hv
        have h2 : cOff = cVmove := hv
        exact absurd h2 (by decide)
      · rw [e] at hv
        have hm : ∀ p O, markCol p O = cCand ∨ markCol p O = cMid := by
          intro p O; unfold markCol; split_ifs <;> simp
        have h2 : markCol (flipX σ' (r.posAt m b))
            ((viewAt r m b).image fun x : P × Col => (flipX σ' x.1, x.2)) = cVmove := hv
        rcases hm (flipX σ' (r.posAt m b))
            ((viewAt r m b).image fun x : P × Col => (flipX σ' x.1, x.2)) with e' | e' <;>
          rw [e'] at h2 <;> exact absurd h2 (by decide)
      · have hbs := ((hQm b).2.2.2.1 (Or.inr rfl) (Or.inl hcm)).1
        have his := ((hQm i).2.2.2.2.2 rfl).1
        have hlt : r.posAt m b 1 < r.posAt m i 1 := by
          rw [hbs]; linarith [htop b hbi]
        have hne := PhaseCertS2Step.s2_above_ne r m (hsep m hmt.le) b i σ' hlt
        rw [hab] at hne
        exact Finset.not_nonempty_empty hne
      · obtain ⟨x, hx⟩ := hab
        have hxO := (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1
        obtain ⟨e, -, rfl⟩ := PhaseCertS1Step.p1_mem r m b σ' hxO
        have hec : colAt r m e = cPivot := hall (flipX σ' (r.posAt m e), colAt r m e) hx
        have hei : e = i := by
          by_contra hei
          by_cases heb : e = b
          · rw [heb, hcm] at hec; exact absurd hec (by decide)
          · rcases ((hS2 m hmt.le) e hei heb).1 with h' | h' <;> rw [h'] at hec <;>
              exact absurd hec (by decide)
        rw [hei] at hec
        exact hiq (q_stay inst r d hadm m i (by rw [hec]; decide) t hmt.le)
  · unfold tgt; rw [hph]; exact hmb y hph

/-- **The horizontal gap at `t`** (the argument of `PhaseCertS2Cut.s2_gap`, at any time `T`
before the first ready time at which `b` shows `horizontal move`, `align move` or `pivot`): `i`
showed `pivot` earlier, and the `x` clauses of `i` and `b` hold at `T` with values `14` apart. -/
theorem lp_gap {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (i b : Fin k)
    (htop : ∀ l, l ≠ i → inst.start l 1 < inst.start i 1) (hbi : b ≠ i) (T : ℕ)
    (hQ : ∀ s < T, PhaseCertS2Step.SQ inst r i b s) (hP' : ∀ s < T, S2Pre inst r i b s)
    (hnr : ∀ s < T, ¬ ReadyS1 r s)
    (hsep : ∀ s < T, ∀ x y : Fin k, x ≠ y → 2 ≤ dist (r.posAt s x) (r.posAt s y))
    (hbH : PhaseCertS2Cut.IsH (colAt r T b)) :
    (∃ m < T, colAt r m i = cPivot) ∧ ∃ Xi Xb : ℝ, 14 ≤ |Xi - Xb| ∧
      PhaseCertS2Cut.XW r i Xi T ∧ PhaseCertS2Cut.XW r b Xb T := by
  classical
  have hex : ∃ n, PhaseCertS2Cut.IsH (colAt r n b) ∧ n ≤ T := ⟨T, hbH, le_rfl⟩
  obtain ⟨hn0H, hn0T⟩ := Nat.find_spec hex
  have hn0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, col_zero inst r d hadm b] at hn0H
    rcases hn0H with h | h | h <;> exact absurd h (by decide)
  obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hunH : ¬ PhaseCertS2Cut.IsH (colAt r u b) := fun h =>
    Nat.find_min hex (by omega : u < Nat.find hex) ⟨h, by omega⟩
  rw [hu] at hn0H hn0T
  have huT : u < T := by omega
  rcases PhaseCertS2Step.s2_ev inst r d hadm u b with ⟨hcol, -, -⟩ |
      ⟨m, σ, hm, -, hidle, hσ, hcm, -, hcol, hph⟩ | ⟨hcol, -⟩ | ⟨hcol, -⟩
  · rw [hcol] at hn0H; exact absurd hn0H hunH
  · have hmT : m < T := by omega
    have hT := PhaseCertS2Step.s2_notwo htop (hQ m hmT) (hP' m hmT) (hnr m hmT) b σ
    have hbv : colAt r m b = cVmove := by
      have hH := hn0H
      rw [hcol] at hH
      have low : colAt r m b = cOff ∨ colAt r m b = cMid ∨ colAt r m b = cCand → False := by
        intro hc
        rcases (PhaseCertS2Step.s2_low htop hbi (hQ m hmT) (hP' m hmT) (hsep m hmT) b σ hσ hT
          hc).1 with ⟨h1, -⟩ | ⟨h1, -⟩
        · rcases h1 with e | e | e <;> rw [e] at hH <;> rcases hH with h | h | h <;>
            exact absurd h (by decide)
        · rw [h1] at hH; rcases hH with h | h | h <;> exact absurd h (by decide)
      rcases PhaseCertS2Step.s2_cases (hQ m hmT b).1 with hc | hc | hc | hc | hc | hc | hc
      · exact absurd (Or.inl hc) low
      · exact absurd (Or.inr (Or.inl hc)) low
      · exact absurd (Or.inr (Or.inr hc)) low
      · exact hc
      all_goals exact absurd (by rw [hcm, hc]; first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) hunH
    have hip : colAt r m i = cPivot :=
      PhaseCertS2Cut.cut_w inst r d hadm i b htop hbi T hQ hP' hnr hsep m hmT.le hbv
    have hbh : inst.start i 1 + 8 < r.posAt m b 1 :=
      ((hQ m hmT b).2.2.1 hbv).2 (fun y hy => by rw [hidle] at hy; cases hy)
    have hih : inst.start i 1 + 8 < r.posAt m i 1 :=
      ((hQ m hmT i).2.1 (by rw [hip]; decide)).1
    have hsee : SeesFatBoundary (r.posAt m) b i :=
      PivotsS1AlignSight.al_sight (r.posAt m) b i hbi (inst.start i 1) (by linarith)
        (by linarith) (fun l hlb hli => by
          rw [((hP' m hmT) l hli hlb).2.1]; exact (htop l hli).le)
    have hsib := hsep m hmT i b (Ne.symm hbi)
    have hmem := view_oth r m b i (Ne.symm hbi) hsee hsib
    have hgap := PhaseCertS2Cut.cut_gap hσ (r.posAt m b) (viewAt r m b) _ hmem hsib
    rw [hbv] at hph
    have hXb : PhaseCertS2Cut.XW r b ((gRule σ (r.posAt m b) cVmove (viewAt r m b)).2 0)
        (u + 1) :=
      ⟨fun y hy => (by rw [hph] at hy; injection hy with e; rw [← e]), fun hn => absurd hph (hn _)⟩
    have hXbT := PhaseCertS2Cut.cut_xw_all inst r d hadm b _ (u + 1) T
      (fun w' h1 h2 => PhaseCertS2Cut.cut_closeH inst r d hadm i b htop T hQ hP' hnr b (u + 1)
        hn0H w' h1 h2.le)
      hXb T (by omega) le_rfl
    have hXi : PhaseCertS2Cut.XW r i (r.posAt m i 0) m :=
      ⟨fun y hy => (by rw [piv_pending inst r d hadm m i y hip hy]), fun _ => rfl⟩
    have hXiT := PhaseCertS2Cut.cut_xw_all inst r d hadm i _ m T
      (fun w' h1 h2 => PhaseCertS2Cut.cut_closeH inst r d hadm i b htop T hQ hP' hnr i m
        (Or.inr (Or.inr hip)) w' h1 h2.le) hXi T hmT.le le_rfl
    refine ⟨⟨m, hmT, hip⟩, r.posAt m i 0, (gRule σ (r.posAt m b) cVmove (viewAt r m b)).2 0,
      ?_, hXiT, hXbT⟩
    rw [abs_sub_comm]
    exact hgap
  · rw [hcol] at hn0H; exact absurd hn0H hunH
  · rw [hcol] at hn0H; exact absurd hn0H hunH

/-- **Leader moves**: a pre-ready idle *Look* of `j ∈ {i, b}` showing `vertical move` or
`horizontal move` (case S2). -/
theorem lead_pre
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i : Fin k) (htop : ∀ l, l ≠ i → inst.start l 1 < inst.start i 1)
    (b : Fin k) (hbi : b ≠ i)
    (hfirst : ∀ m l, l ≠ i → r.ev m = .look l → (r.state m).phase l = .idle →
      colAt r m l ∉ candFam ∪ pivFam → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).1 ∈ candFam ∪ pivFam →
      ∃ m' ≤ m, r.ev m' = .look b ∧ (r.state m').phase b = .idle ∧
        colAt r m' b ∉ candFam ∪ pivFam ∧ ∃ σ' : ℝ, (σ' = 1 ∨ σ' = -1) ∧
        (gRule σ' (r.posAt m' b) (colAt r m' b) (viewAt r m' b)).1 ∈ candFam ∪ pivFam)
    (t : ℕ) (j : Fin k) (hP : ∀ s ≤ t, Inv r s ∧ PhaseQ (S2Pre inst r i b) r i b s)
    (hev : r.ev t = .look j) (hidle : (r.state t).phase j = .idle)
    (hpre : S2Pre inst r i b t ∧ ∀ s ≤ t, ¬ ReadyS1 r s)
    (hno : NoEntryRule r {i, b} t)
    (hjib : j = i ∨ j = b)
    (hcol : colAt r t j = cVmove ∨ colAt r t j = cHmove) :
    ∀ l, l ≠ j → SepAt r (t + 1) j l := by
  classical
  have hS2 : ∀ s ≤ t, S2Pre inst r i b s := by
    intro s hs
    rcases (hP s hs).2.2 with ⟨h, -⟩ | ⟨x, y, t₀, -, ht₀, -, hW⟩
    · exact h
    · exact absurd (readyS1_of_readyW r x y t₀ (hW t₀ le_rfl ht₀).1) (hpre.2 t₀ (ht₀.trans hs))
  have hsep := sep_prefix r (PhaseQ (S2Pre inst r i b) r i b) t hP
  have hQ := PhaseCertS2Step.s2_q_all inst r d hadm i b htop hbi t hS2 hsep hpre.2
  have hEnt : Entrants r {i, b} t := (hP t le_rfl).2.1
  have hinv : Inv r t := (hP t le_rfl).1
  have hQ' : ∀ s < t, PhaseCertS2Step.SQ inst r i b s := fun s hs => hQ s hs.le
  have hS2' : ∀ s < t, S2Pre inst r i b s := fun s hs => hS2 s hs.le
  have hnr' : ∀ s < t, ¬ ReadyS1 r s := fun s hs => hpre.2 s hs.le
  have hsep' : ∀ s < t, ∀ x y : Fin k, x ≠ y → 2 ≤ dist (r.posAt s x) (r.posAt s y) :=
    fun s hs => hsep s hs.le
  have hlead : ∀ w, colAt r t w ∈ candFam ∪ pivFam → w = i ∨ w = b := by
    intro w hw
    by_contra h
    push Not at h
    exact hEnt t le_rfl w (by simp [h.1, h.2]) hw
  have hjhigh : inst.start i 1 + 8 < r.posAt t j 1 := by
    rcases hcol with hv | hh
    · exact (((hQ t le_rfl) j).2.2.1 hv).2 (fun y hy => by rw [hidle] at hy; cases hy)
    · exact (((hQ t le_rfl) j).2.1 (by rw [hh]; decide)).1
  intro l hlj
  apply lp_sep_of_clear r t j l hlj hev hidle hinv
  intro z hz hzp q hq
  obtain ⟨hpos, htg⟩ := lp_new inst r d hadm t j hev hidle
  unfold res at hz
  rw [hpos] at hz
  rcases htg with htg | ⟨σ, hσ, htg⟩
  · rw [htg, segment_same] at hz
    exact absurd hz hzp
  rw [htg] at hz
  obtain ⟨θ, hθ0, -, hz0, hz1, -⟩ := lp_seg hz
  have hT1 : r.posAt t j 1 ≤ (gRule σ (r.posAt t j) (colAt r t j) (viewAt r t j)).2 1 := by
    rcases hcol with hv | hh
    · rw [hv]; exact (lp_vm_y σ _ _).ge
    · rw [hh]; exact q_height σ _ _ _ (by decide)
  have hzy : r.posAt t j 1 ≤ z 1 := by
    rw [hz1]; nlinarith [mul_nonneg hθ0 (sub_nonneg.2 hT1)]
  -- a robot other than `i`, `b`: at its start, not above `start i`
  have hrest : ¬ (l = i ∨ l = b) → 2 < dist z q := by
    intro hlr
    push Not at hlr
    unfold res at hq
    rw [lp_rest_tgt inst r d hadm i b htop t hS2 hQ hpre.2 hno l hlr.1 hlr.2,
      (hS2 t le_rfl l hlr.1 hlr.2).2.1, segment_same, Set.mem_singleton_iff] at hq
    apply lp_far1
    rw [hq]
    have := htop l hlr.1
    rw [abs_of_pos (by linarith)]
    linarith
  by_cases hlr : l = i ∨ l = b
  swap
  · exact hrest hlr
  rcases hcol with hv | hh
  · -- `vertical move`: a horizontal move at the height of `j`
    have hT1eq : (gRule σ (r.posAt t j) (colAt r t j) (viewAt r t j)).2 1 = r.posAt t j 1 := by
      rw [hv]; exact lp_vm_y _ _ _
    rcases hjib with hji | hjb
    · -- `j = i`, `l = b`: `b` is `off`, at its start, and stays
      have hlb : l = b := by
        rcases hlr with h | h
        · exact absurd (h.trans hji.symm) hlj
        · exact h
      have hiv : colAt r t i = cVmove := by rw [← hji]; exact hv
      have hiq : colAt r t i ∉ qFam := by rw [hiv]; decide
      have hboff : colAt r t b = cOff := by
        have hQb := (hQ t le_rfl) b
        rcases PhaseCertS2Step.s2_cases hQb.1 with hc | hc | hc | hc | hc | hc | hc
        · exact hc
        · exact absurd hc (hQb.2.2.2.2.1 hbi).2
        · exact absurd hc (hQb.2.2.2.2.1 hbi).1
        · exact absurd (PhaseCertS2Cut.cut_w inst r d hadm i b htop hbi t hQ' hS2' hnr' hsep' t
            le_rfl hc) (by rw [hiv]; decide)
        all_goals
          exfalso
          obtain ⟨⟨m, hm, hmi⟩, -⟩ := lp_gap inst r d hadm i b htop hbi t hQ' hS2' hnr' hsep'
            (by rw [hc]; first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
              exact Or.inr (Or.inr rfl))
          exact hiq (q_stay inst r d hadm m i (by rw [hmi]; decide) t hm.le)
      obtain ⟨hpb, htb⟩ := lp_boff inst r d hadm i b htop hbi t hS2 hQ hpre.2 hsep hboff hiq
      rw [hlb] at hq
      unfold res at hq
      rw [htb, hpb, segment_same, Set.mem_singleton_iff] at hq
      apply lp_far1
      rw [hq]
      have := htop b hbi
      rw [abs_of_pos (by linarith)]
      linarith
    · -- `j = b`, `l = i`: `i` shows `pivot` (`cut_w`), and `b` moves away from it
      have hli : l = i := by
        rcases hlr with h | h
        · exact h
        · exact absurd (h.trans hjb.symm) hlj
      have hbv : colAt r t b = cVmove := by rw [← hjb]; exact hv
      have hip := PhaseCertS2Cut.cut_w inst r d hadm i b htop hbi t hQ' hS2' hnr' hsep' t le_rfl hbv
      rw [hli] at hq
      unfold res at hq
      rw [pivot_target inst r d hadm t i hip, segment_same, Set.mem_singleton_iff] at hq
      have hih : inst.start i 1 + 8 < r.posAt t i 1 :=
        (((hQ t le_rfl) i).2.1 (by rw [hip]; decide)).1
      have hji : j ≠ i := by rw [hjb]; exact hbi
      have hsee : SeesFatBoundary (r.posAt t) j i :=
        PivotsS1AlignSight.al_sight (r.posAt t) j i hji (inst.start i 1) (by linarith)
          (by linarith) (fun m hmj hmi => by
            rw [((hS2 t le_rfl) m hmi (fun h => hmj (h.trans hjb.symm))).2.1]
            exact (htop m hmi).le)
      have hsji : 2 ≤ dist (r.posAt t j) q := by rw [hq]; exact hsep t le_rfl j i hji
      by_cases hx : r.posAt t i 0 = r.posAt t j 0
      · exact lp_geom_eq hT1eq (by rw [hq]; exact hx) hsji hz1 hzp
      · obtain ⟨e, he, hei⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
            e * (r.posAt t i 0 - r.posAt t j 0) < 0 := by
          rcases lt_or_gt_of_ne hx with h | h
          · exact ⟨1, Or.inl rfl, by linarith⟩
          · exact ⟨-1, Or.inr rfl, by linarith⟩
        have hin : Inward e (inst.start i 1 + 1) (r.posAt t j) (viewAt r t j) := by
          intro x hx' hcond
          obtain ⟨w, hwj, rfl⟩ := oth_view hx'
          by_cases hwi : w = i
          · rw [hwi]; exact hei
          · exfalso
            obtain ⟨hwc, hwp, -⟩ := (hS2 t le_rfl) w hwi (fun h => hwj (h.trans hjb.symm))
            rcases hcond with h | h
            · change inst.start i 1 + 1 ≤ r.posAt t w 1 at h
              rw [hwp] at h
              linarith [htop w hwi]
            · change colAt r t w ∈ candFam ∪ pivFam at h
              rcases hwc with h' | h' <;> rw [h'] at h <;> exact absurd h (by decide)
        have hw : Witness (inst.start i 1 + 1) (r.posAt t j) (viewAt r t j) :=
          ⟨(r.posAt t i, colAt r t i),
            view_oth r t j i (Ne.symm hji) hsee (hsep t le_rfl i j (Ne.symm hji)),
            by show inst.start i 1 + 1 ≤ r.posAt t i 1; linarith,
            Or.inr (by show colAt r t i ∈ candFam ∪ pivFam; rw [hip]; decide)⟩
        have hno' := PhaseCertS2Step.s2_notwo htop (hQ t le_rfl) (hS2 t le_rfl)
          (hpre.2 t le_rfl) j σ
        have hdir : 0 ≤ e * ((gRule σ (r.posAt t j) (colAt r t j) (viewAt r t j)).2 0 -
            r.posAt t j 0) :=
          g_end_dir hσ he (by rw [hv]; exact Or.inr (Or.inr (Or.inl rfl))) (by linarith) hin
            hno' (fun _ => hw)
        exact lp_geom he hT1eq hdir (by rw [hq]; exact hei.le) hsji hθ0 hz0 hz1 hzp
  · -- `horizontal move`: a vertical move up to the other leader, at least `14` aside
    have hT0 : (gRule σ (r.posAt t j) (colAt r t j) (viewAt r t j)).2 0 = r.posAt t j 0 := by
      rw [hh]; exact g_x_fixed hσ _ _ _ (Or.inl rfl)
    have hz0' : z 0 = r.posAt t j 0 := by rw [hz0, hT0]; ring
    have hTne : (gRule σ (r.posAt t j) (colAt r t j) (viewAt r t j)).2 ≠ r.posAt t j := by
      intro hTe
      apply hzp
      apply point_ext hz0'
      rw [hz1, hTe]; ring
    have hmv : (gRule σ (r.posAt t j) cHmove (viewAt r t j)).2 ≠ r.posAt t j := by
      rw [← hh]; exact hTne
    obtain ⟨x, hx, hxc, -⟩ := lp_hm_glob hσ _ _ hmv
    obtain ⟨w, hwj, rfl⟩ := oth_view hx
    change colAt r t w = cPivot at hxc
    have hwl := hlead w (by rw [hxc]; decide)
    have hlw : l = w := by
      rcases hjib with h1 | h1 <;> rcases hlr with h2 | h2 <;> rcases hwl with h3 | h3 <;>
        first
        | exact h2.trans h3.symm
        | exact absurd (h2.trans h1.symm) hlj
        | exact absurd (h3.trans h1.symm) hwj
    rw [hlw] at hq
    unfold res at hq
    rw [pivot_target inst r d hadm t w hxc, segment_same, Set.mem_singleton_iff] at hq
    have hbH : PhaseCertS2Cut.IsH (colAt r t b) := by
      rcases hjib with h1 | h1
      · have hwb : w = b := by
          rcases hwl with h3 | h3
          · exact absurd (h3.trans h1.symm) hwj
          · exact h3
        rw [← hwb, hxc]; exact Or.inr (Or.inr rfl)
      · rw [← h1, hh]; exact Or.inl rfl
    obtain ⟨-, Xi, Xb, h14, hXi, hXb⟩ :=
      lp_gap inst r d hadm i b htop hbi t hQ' hS2' hnr' hsep' hbH
    have hjX : ∀ X, PhaseCertS2Cut.XW r j X t → r.posAt t j 0 = X :=
      fun X h => h.2 (fun y hy => by rw [hidle] at hy; cases hy)
    have hwX : ∀ X, PhaseCertS2Cut.XW r w X t → r.posAt t w 0 = X :=
      fun X h => PhaseCertS2Cut.cut_xw_final inst r d hadm w X t hxc h
    have hgapjw : 14 ≤ |r.posAt t j 0 - r.posAt t w 0| := by
      rcases hjib with h1 | h1 <;> rcases hwl with h3 | h3
      · exact absurd (h3.trans h1.symm) hwj
      · rw [hjX Xi (by rw [h1]; exact hXi), hwX Xb (by rw [h3]; exact hXb)]; exact h14
      · rw [hjX Xb (by rw [h1]; exact hXb), hwX Xi (by rw [h3]; exact hXi), abs_sub_comm]
        exact h14
      · exact absurd (h3.trans h1.symm) hwj
    apply lp_far0
    rw [hq, hz0']
    linarith

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertS2LookPreLead
