module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertS1Step

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertS2Step (piece of #3799)

**One step of the S2 pre-ready clause.** Before the first ready time, every robot other than
`i`, `b` keeps showing `off`/`mid`, stays at its start point, and any pending move targets it.
The non-entry rule up to `t` (`hno`, supplied by the consumer from `NoEntryObl`) is given.

Common hypotheses: an admitted run from a legal start of case S2 (`i` the unique robot of the
topmost start line), and the second pivot `b ≠ i` chosen by the run as the robot with the **first
entering idle Look** among the robots other than `i` (`hfirst`: every idle *Look* of a robot
`l ≠ i` not showing a colour of `candFam ∪ pivFam` whose rule output (for `σ = ±1`) enters
`candFam ∪ pivFam` comes no earlier than such a *Look* of `b`; if no robot other than `i` ever has
an entering *Look*, `b` is any robot `≠ i`).  The choice is rule-level, not colour-level, so that a
robot that crashes between its entering *Look* and its *Compute* is still the second pivot.

Proof (hub task #3816).  A prefix invariant `SQ` (helper, proved by induction on the prefix from
`S2Pre`, `Inv` and `¬ ReadyS1` alone): every robot shows `off`, `mid`, `cand`, `vertical move`,
`horizontal move`, `align move` or `pivot`; a robot of `qFam` and every pending target of a
`vertical move` robot are more than `8` above the start of `i`; `i` and `b` showing
`off`/`mid`/`cand` are at their start points; no robot other than `i` shows `cand` or `mid`; `i`
never goes below its start line.  From it no robot sees two pivots on one line before the first
ready time (`s2_notwo`: two `pivot` robots on one line would make a ready time), so an
`off`/`mid` robot applies `selectRule`, and `select_quiet` with `hno` keeps it at its start.
`hfirst` is not needed.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.2 case S2 before the first ready time (the S2 pieces #3431–#3434, #3637–#3642 in prefix form) | `s2_step` | PROVED |
| (helper) the S2 prefix invariant | `SQ`, `s2_q_all` | PROVED |
| (helper) no two-pivot view before the first ready time | `s2_notwo` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertS2Step

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- The colours shown before the first ready time of case S2. -/
def allowedC : Finset Col := {cOff, cMid, cCand, cVmove, cHmove, cAmove, cPivot}

theorem s2_cases {c : Col} (h : c ∈ allowedC) :
    c = cOff ∨ c = cMid ∨ c = cCand ∨ c = cVmove ∨ c = cHmove ∨ c = cAmove ∨ c = cPivot := by
  revert h; revert c; decide

theorem s2_piv_col {c : Col} (h1 : c ∈ allowedC) (h2 : c ∈ pivFam) : c = cPivot := by
  revert h1 h2; revert c; decide

/-- The S2 prefix invariant for one robot `j` at `t`. -/
def SQj {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst) (i b : Fin k) (t : ℕ)
    (j : Fin k) : Prop :=
  colAt r t j ∈ allowedC ∧
  (colAt r t j ∈ qFam → inst.start i 1 + 8 < r.posAt t j 1 ∧
      ∀ y : P, (r.state t).phase j = .moving y → inst.start i 1 + 8 < y 1) ∧
  (colAt r t j = cVmove →
      (∀ y : P, (r.state t).phase j = .moving y → inst.start i 1 + 8 < y 1) ∧
      ((∀ y : P, (r.state t).phase j ≠ .moving y) → inst.start i 1 + 8 < r.posAt t j 1)) ∧
  ((j = i ∨ j = b) → (colAt r t j = cOff ∨ colAt r t j = cMid ∨ colAt r t j = cCand) →
      r.posAt t j = inst.start j ∧ ∀ y : P, (r.state t).phase j = .moving y → y = inst.start j) ∧
  (j ≠ i → colAt r t j ≠ cCand ∧ colAt r t j ≠ cMid) ∧
  (j = i → inst.start i 1 ≤ r.posAt t j 1 ∧
      ∀ y : P, (r.state t).phase j = .moving y → inst.start i 1 ≤ y 1)

/-- The S2 prefix invariant at `t`. -/
def SQ {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst) (i b : Fin k) (t : ℕ) :
    Prop :=
  ∀ j, SQj inst r i b t j

/-- One event on one robot: unchanged (or an idle *Look*), a *Compute* of a snapshot taken at
an idle *Look* at `m < t`, a progress step, or an arrival. -/
theorem s2_ev {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (l : Fin k) :
    (colAt r (t + 1) l = colAt r t l ∧ r.posAt (t + 1) l = r.posAt t l ∧
      ∀ y : P, (r.state (t + 1)).phase l = .moving y ↔ (r.state t).phase l = .moving y) ∨
    (∃ m σ, m < t ∧ r.ev m = .look l ∧ (r.state m).phase l = .idle ∧ (σ = 1 ∨ σ = -1) ∧
      colAt r t l = colAt r m l ∧ r.posAt (t + 1) l = r.posAt m l ∧
      colAt r (t + 1) l = (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).1 ∧
      (r.state (t + 1)).phase l =
        .moving (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).2) ∨
    (colAt r (t + 1) l = colAt r t l ∧ ∃ y : P, (r.state t).phase l = .moving y ∧
      (r.state (t + 1)).phase l = .moving y ∧ r.posAt (t + 1) l ∈ segment ℝ (r.posAt t l) y) ∨
    (colAt r (t + 1) l = colAt r t l ∧ ∃ y : P, (r.state t).phase l = .moving y ∧
      (r.state (t + 1)).phase l = .idle ∧ r.posAt (t + 1) l = y) := by
  have hc := PhaseCertS1Step.p1_cases
    (alg := PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_fat ((bhagatProg.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) l
  rw [← PhaseCertS1Step.p1_step_state] at hc
  rcases hc with ⟨hc, hp⟩ | ⟨hidle, hc, hp⟩ | ⟨hev, a', cf, hph', hc⟩ | ⟨y, q, hy', hq, hc, hp⟩ |
      ⟨hev, y, hy', hc, hp⟩
  · left
    refine ⟨?_, ?_, fun y => by rw [hp]⟩
    · show ((r.state (t + 1)).conf l).1.2 = _
      rw [hc]; rfl
    · show ((r.state (t + 1)).conf l).1.1 = _
      rw [hc]; rfl
  · left
    refine ⟨?_, ?_, fun y => ?_⟩
    · show ((r.state (t + 1)).conf l).1.2 = _
      rw [hc]; rfl
    · show ((r.state (t + 1)).conf l).1.1 = _
      rw [hc]; rfl
    · rw [hp, hidle]
      exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  · right; left
    obtain ⟨hposcf, σ, hσ, hcol', hph''⟩ := Bridge.compute_gRule inst r d hadm t l a' cf hev hph'
    obtain ⟨s, hst, hevs, hidles, -, hcf, hcolst⟩ := EntryLook.el_inv r t l a' cf hph'
    subst hcf
    refine ⟨s, σ, hst, hevs, hidles, hσ, hcolst, ?_, hcol', hph''⟩
    show ((r.state (t + 1)).conf l).1.1 = _
    rw [hc]
    exact hposcf.symm
  · right; right; left
    refine ⟨?_, y, hy', by rw [hp]; exact hy', ?_⟩
    · show ((r.state (t + 1)).conf l).1.2 = _
      rw [hc]; try rfl
    · show ((r.state (t + 1)).conf l).1.1 ∈ _
      rw [hc]
      exact hq
  · right; right; right
    refine ⟨?_, y, hy', hp, ?_⟩
    · show ((r.state (t + 1)).conf l).1.2 = _
      rw [hc]; try rfl
    · show ((r.state (t + 1)).conf l).1.1 = _
      rw [hc]; try rfl

/-- The selection rule of an `off` robot, by branch. -/
theorem s2_sel (p : P) (O : Finset (P × Col)) :
    selectRule p cOff O = (cOff, p) ∨
    (selectRule p cOff O = (markCol p O, p) ∧
      (aboveS p O = ∅ ∨ ∃ x ∈ lineS p O, x.2 = cCand ∨ x.2 = cMid)) ∨
    (aboveS p O = ∅ ∧ selectRule p cOff O = (cVmove, vDest p O)) ∨
    ((aboveS p O).Nonempty ∧ (∀ x ∈ aboveS p O, x.2 = cPivot) ∧
      selectRule p cOff O = (cVmove, !₂[p 0, aboveY p O])) := by
  unfold selectRule
  rw [ite_eq_right (fun h => h rfl)]
  split_ifs with h2 h3 h4 h5
  · right; right; left; exact ⟨h2.1, rfl⟩
  · right; left; exact ⟨rfl, Or.inl h2.1⟩
  · right; left; exact ⟨rfl, Or.inr h4.2.2⟩
  · right; right; right
    exact ⟨Finset.card_pos.1 (by rw [h5.1]; norm_num), h5.2.1, rfl⟩
  · left; rfl

/-- A robot strictly below another robot sees some robot above it. -/
theorem s2_above_ne {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (m : ℕ)
    (hsep : ∀ x y : Fin k, x ≠ y → 2 ≤ dist (r.posAt m x) (r.posAt m y))
    (j e : Fin k) (σ : ℝ) (h : r.posAt m j 1 < r.posAt m e 1) :
    (aboveS (flipX σ (r.posAt m j))
      ((viewAt r m j).image fun x : P × Col => (flipX σ x.1, x.2))).Nonempty := by
  obtain ⟨e', hel, he1, hse⟩ := SeesAbove.sees_above (r.posAt m) hsep j ⟨e, h⟩
  refine ⟨_, PhaseCertS1Step.p1_mem_above (PhaseCertS1Step.p1_in_view r m j e' σ hel hse) ?_⟩
  show flipX σ (r.posAt m j) 1 < flipX σ (r.posAt m e') 1
  rw [EntryRule.er_fl1, EntryRule.er_fl1]
  exact he1

/-- The vertical destination of a robot that sees some robot is more than `8` higher. -/
theorem s2_vd {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (m : ℕ)
    (hsep : ∀ x y : Fin k, x ≠ y → 2 ≤ dist (r.posAt m x) (r.posAt m y))
    (j e : Fin k) (hej : e ≠ j) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    r.posAt m j 1 + 8 < vDest (flipX σ (r.posAt m j))
      ((viewAt r m j).image fun x : P × Col => (flipX σ x.1, x.2)) 1 := by
  have hne : (oth (flipX σ (r.posAt m j))
      ((viewAt r m j).image fun x : P × Col => (flipX σ x.1, x.2))).Nonempty := by
    obtain ⟨e', hej', hse⟩ := PhaseCertS1Step.p1_sees_some (r.posAt m) hsep j e hej
    refine ⟨_, PhaseCertS1Step.p1_mem_oth (PhaseCertS1Step.p1_in_view r m j e' σ hej' hse) ?_⟩
    intro h
    have h' : flipX σ (r.posAt m e') = flipX σ (r.posAt m j) := h
    have h2 := hsep e' j hej'
    rw [PhaseCertS1Step.p1_flip_inj hσ h', dist_self] at h2
    norm_num at h2
  have hs2 : ∀ x ∈ oth (flipX σ (r.posAt m j))
      ((viewAt r m j).image fun x : P × Col => (flipX σ x.1, x.2)),
      2 ≤ dist x.1 (flipX σ (r.posAt m j)) := by
    intro x hx
    have hx' := Finset.mem_filter.1 hx
    obtain ⟨e', -, rfl⟩ := PhaseCertS1Step.p1_mem r m j σ hx'.1
    have hne' : e' ≠ j := by
      rintro rfl
      exact hx'.2 rfl
    exact PhaseCertS1Step.p1_flip_sep hσ (hsep e' j hne')
  have h := PhaseCertS1Step.p1_vdest _ _ hne hs2
  rw [EntryRule.er_fl1] at h
  exact h

/-- **No two-pivot view before the first ready time** (case S2, from the prefix invariant). -/
theorem s2_notwo {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {i b : Fin k} (htop : ∀ l, l ≠ i → inst.start l 1 < inst.start i 1) {m : ℕ}
    (hQ : SQ inst r i b m) (hP : S2Pre inst r i b m) (hnr : ¬ ReadyS1 r m) (l : Fin k) (σ : ℝ) :
    ¬ TwoPiv ((viewAt r m l).image fun x : P × Col => (flipX σ x.1, x.2)) := by
  set O' := (viewAt r m l).image fun x : P × Col => (flipX σ x.1, x.2) with hO'
  rintro ⟨h2, hpy⟩
  obtain ⟨x, hx, y, hy', hxy⟩ := Finset.one_lt_card.1 (by rw [h2]; norm_num : 1 < (pivs O').card)
  have hne : (pivs O').Nonempty := ⟨x, hx⟩
  have bnd : ∀ z ∈ pivs O', z.1 1 = pY O' := by
    intro z hz
    have h1 : pyMin O' ≤ z.1 1 := by
      unfold pyMin
      rw [dite_eq_left hne]
      exact Finset.inf'_le (fun x : P × Col => x.1 1) hz
    have h3 : z.1 1 ≤ pY O' := by
      unfold pY
      rw [dite_eq_left hne]
      exact Finset.le_sup' (fun x : P × Col => x.1 1) hz
    linarith
  have hxy1 := (bnd x hx).trans (bnd y hy').symm
  have hxm := Finset.mem_filter.1 hx
  have hym := Finset.mem_filter.1 hy'
  obtain ⟨jx, -, rfl⟩ := PhaseCertS1Step.p1_mem r m l σ hxm.1
  obtain ⟨jy, -, rfl⟩ := PhaseCertS1Step.p1_mem r m l σ hym.1
  have hjj : jx ≠ jy := by
    rintro rfl
    exact hxy rfl
  have hyeq : r.posAt m jx 1 = r.posAt m jy 1 := by
    have h' : flipX σ (r.posAt m jx) 1 = flipX σ (r.posAt m jy) 1 := hxy1
    rwa [EntryRule.er_fl1, EntryRule.er_fl1] at h'
  have hpv : ∀ e, colAt r m e ∈ pivFam → (e = i ∨ e = b) ∧ colAt r m e = cPivot := by
    intro e he
    refine ⟨?_, s2_piv_col (hQ e).1 he⟩
    by_contra hn
    push Not at hn
    rcases (hP e hn.1 hn.2).1 with hc | hc <;> rw [hc] at he <;> exact absurd he (by decide)
  obtain ⟨hjx, hcx⟩ := hpv jx hxm.2
  obtain ⟨hjy, hcy⟩ := hpv jy hym.2
  have h8 := ((hQ jx).2.1 (by rw [hcx]; decide)).1
  apply hnr
  refine ⟨jx, jy, hjj, hcx, hcy, hyeq, fun e he1 he2 => ?_⟩
  have hei : e ≠ i ∧ e ≠ b := by
    rcases hjx with rfl | rfl <;> rcases hjy with rfl | rfl
    · exact absurd rfl hjj
    · exact ⟨he1, he2⟩
    · exact ⟨he2, he1⟩
    · exact absurd rfl hjj
  obtain ⟨hc, hp, -⟩ := hP e hei.1 hei.2
  refine ⟨hc, ?_⟩
  rw [hp]
  linarith [htop e hei.1]

/-- **The rule of an `off`/`mid`/`cand` robot** before the first ready time: it stays put with
one of these colours, or turns `vertical move` towards a point more than `8` above the start of
`i`; a robot other than `i` never turns `cand` or `mid`. -/
theorem s2_low {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {i b : Fin k} (htop : ∀ l, l ≠ i → inst.start l 1 < inst.start i 1) (hbi : b ≠ i)
    {m : ℕ} (hQ : SQ inst r i b m) (hP : S2Pre inst r i b m)
    (hsep : ∀ x y : Fin k, x ≠ y → 2 ≤ dist (r.posAt m x) (r.posAt m y))
    (j : Fin k) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hT : ¬ TwoPiv ((viewAt r m j).image fun x : P × Col => (flipX σ x.1, x.2)))
    (hc : colAt r m j = cOff ∨ colAt r m j = cMid ∨ colAt r m j = cCand) :
    ((((gRule σ (r.posAt m j) (colAt r m j) (viewAt r m j)).1 = cOff ∨
        (gRule σ (r.posAt m j) (colAt r m j) (viewAt r m j)).1 = cMid ∨
        (gRule σ (r.posAt m j) (colAt r m j) (viewAt r m j)).1 = cCand) ∧
      (gRule σ (r.posAt m j) (colAt r m j) (viewAt r m j)).2 = r.posAt m j) ∨
     ((gRule σ (r.posAt m j) (colAt r m j) (viewAt r m j)).1 = cVmove ∧
      inst.start i 1 + 8 < (gRule σ (r.posAt m j) (colAt r m j) (viewAt r m j)).2 1)) ∧
    (j ≠ i → (gRule σ (r.posAt m j) (colAt r m j) (viewAt r m j)).1 ≠ cCand ∧
      (gRule σ (r.posAt m j) (colAt r m j) (viewAt r m j)).1 ≠ cMid) := by
  have hK2 := (hQ i).2.2.2.2.2 rfl
  have hlow : j ≠ i → r.posAt m j = inst.start j ∧ r.posAt m j 1 < r.posAt m i 1 := by
    intro hji
    have hs : r.posAt m j = inst.start j := by
      by_cases hjb : j = b
      · exact ((hQ j).2.2.2.1 (Or.inr hjb) hc).1
      · exact (hP j hji hjb).2.1
    refine ⟨hs, ?_⟩
    rw [hs]
    linarith [htop j hji, hK2.1]
  have hvd : j = i → inst.start i 1 + 8 < vDest (flipX σ (r.posAt m j))
      ((viewAt r m j).image fun x : P × Col => (flipX σ x.1, x.2)) 1 := by
    intro hji
    have h1 := s2_vd r m hsep j b (by rw [hji]; exact hbi) σ hσ
    have h2 : r.posAt m j = inst.start j := ((hQ j).2.2.2.1 (Or.inl hji) hc).1
    have h3 : r.posAt m j 1 = inst.start i 1 := by rw [h2, hji]
    linarith
  rcases hc with hc | hc | hc
  · rw [hc]
    have hB := PhaseCertS1Step.p1_b_off (flipX σ (r.posAt m j)) cOff
      ((viewAt r m j).image fun x : P × Col => (flipX σ x.1, x.2)) (Or.inl rfl) hT
    rcases s2_sel (flipX σ (r.posAt m j))
        ((viewAt r m j).image fun x : P × Col => (flipX σ x.1, x.2)) with
      h | ⟨h, hmk⟩ | ⟨hab, h⟩ | ⟨hab, hpv, h⟩
    · rw [PhaseCertS1Step.p1_gstay hσ (hB.trans h)]
      exact ⟨Or.inl ⟨Or.inl rfl, rfl⟩, fun _ => ⟨by show cOff ≠ cCand; decide, by show cOff ≠ cMid; decide⟩⟩
    · rw [PhaseCertS1Step.p1_gstay hσ (hB.trans h)]
      refine ⟨Or.inl ⟨?_, rfl⟩, fun hji => ?_⟩
      · show markCol _ _ = cOff ∨ markCol _ _ = cMid ∨ markCol _ _ = cCand
        unfold markCol
        split_ifs
        · right; right; rfl
        · right; left; rfl
      · exfalso
        obtain ⟨-, hlt⟩ := hlow hji
        rcases hmk with hab | ⟨x, hx, hxc⟩
        · exact (Finset.nonempty_iff_ne_empty.1 (s2_above_ne r m hsep j i σ hlt)) hab
        · have hx1 := Finset.mem_filter.1 hx
          have hx0 := Finset.mem_filter.1 hx1.1
          obtain ⟨e, -, rfl⟩ := PhaseCertS1Step.p1_mem r m j σ hx0.1
          have he1 : r.posAt m e 1 = r.posAt m j 1 := by
            have h' : flipX σ (r.posAt m e) 1 = flipX σ (r.posAt m j) 1 := hx1.2
            rwa [EntryRule.er_fl1, EntryRule.er_fl1] at h'
          by_cases hei : e = i
          · rw [hei] at he1
            linarith
          · have hK := (hQ e).2.2.2.2.1 hei
            rcases hxc with h' | h'
            · exact hK.1 h'
            · exact hK.2 h'
    · by_cases hji : j = i
      · obtain ⟨m1, m2⟩ := PhaseCertS1Step.p1_gmove (hB.trans h)
        refine ⟨Or.inr ⟨m1, ?_⟩, fun h' => absurd hji h'⟩
        rw [m2]
        exact hvd hji
      · exact absurd hab
          (Finset.nonempty_iff_ne_empty.1 (s2_above_ne r m hsep j i σ (hlow hji).2))
    · obtain ⟨m1, m2⟩ := PhaseCertS1Step.p1_gmove (hB.trans h)
      refine ⟨Or.inr ⟨m1, ?_⟩, fun _ => by rw [m1]; decide⟩
      rw [m2]
      obtain ⟨x, hx⟩ := hab
      have hle : x.1 1 ≤ aboveY (flipX σ (r.posAt m j))
          ((viewAt r m j).image fun x : P × Col => (flipX σ x.1, x.2)) := by
        unfold aboveY
        rw [dite_eq_left ⟨x, hx⟩]
        exact Finset.le_sup' (fun x : P × Col => x.1 1) hx
      have hxpiv := hpv x hx
      have hxa := Finset.mem_filter.1 hx
      have hx0 := Finset.mem_filter.1 hxa.1
      obtain ⟨e, -, rfl⟩ := PhaseCertS1Step.p1_mem r m j σ hx0.1
      have hce : colAt r m e = cPivot := hxpiv
      have hq : colAt r m e ∈ qFam := by rw [hce]; decide
      have h1 := ((hQ e).2.1 hq).1
      have h2 : flipX σ (r.posAt m e) 1 = r.posAt m e 1 := EntryRule.er_fl1 σ _
      have hle' : flipX σ (r.posAt m e) 1 ≤ aboveY (flipX σ (r.posAt m j))
          ((viewAt r m j).image fun x : P × Col => (flipX σ x.1, x.2)) := hle
      have h3 : (!₂[(flipX σ (r.posAt m j)) 0, aboveY (flipX σ (r.posAt m j))
          ((viewAt r m j).image fun x : P × Col => (flipX σ x.1, x.2))] : P) 1 =
          aboveY (flipX σ (r.posAt m j))
            ((viewAt r m j).image fun x : P × Col => (flipX σ x.1, x.2)) := by simp
      rw [h3]
      linarith
  · rw [hc]
    have hB := PhaseCertS1Step.p1_b_off (flipX σ (r.posAt m j)) cMid
      ((viewAt r m j).image fun x : P × Col => (flipX σ x.1, x.2)) (Or.inr rfl) hT
    rw [PhaseCertS1Step.p1_gstay hσ (hB.trans (PhaseCertS1Step.p1_sel_mid _ _))]
    exact ⟨Or.inl ⟨Or.inr (Or.inl rfl), rfl⟩, fun hji => absurd hc ((hQ j).2.2.2.2.1 hji).2⟩
  · rw [hc]
    have hB := PhaseCertS1Step.p1_b_cand (flipX σ (r.posAt m j))
      ((viewAt r m j).image fun x : P × Col => (flipX σ x.1, x.2))
    by_cases hji : j = i
    · rcases PhaseCertS1Step.p1_cand (flipX σ (r.posAt m j))
          ((viewAt r m j).image fun x : P × Col => (flipX σ x.1, x.2)) with h | h
      · obtain ⟨m1, m2⟩ := PhaseCertS1Step.p1_gmove (hB.trans h)
        exact ⟨Or.inr ⟨m1, by rw [m2]; exact hvd hji⟩, fun h' => absurd hji h'⟩
      · rw [PhaseCertS1Step.p1_gstay hσ (hB.trans h)]
        exact ⟨Or.inl ⟨Or.inr (Or.inr rfl), rfl⟩, fun h' => absurd hji h'⟩
    · exact absurd hc ((hQ j).2.2.2.2.1 hji).1

/-- **The rule of a leader that left the topmost line**: `horizontal move`, `align move` and
`pivot` output one of these colours when no two pivots are seen on one line. -/
theorem s2_high (σ : ℝ) (p : P) (c : Col) (O : Finset (P × Col))
    (hc : c = cHmove ∨ c = cAmove ∨ c = cPivot)
    (hT : ¬ TwoPiv (O.image fun x : P × Col => (flipX σ x.1, x.2))) :
    (gRule σ p c O).1 = cHmove ∨ (gRule σ p c O).1 = cAmove ∨ (gRule σ p c O).1 = cPivot := by
  rw [PhaseCertS1Step.p1_g1]
  rcases hc with rfl | rfl | rfl
  · rw [PhaseCertS1Step.p1_b_hmove]
    exact (PhaseCertS1Step.p1_hmove _ _).1
  · rw [PhaseCertS1Step.p1_b_amove]
    right; right; rfl
  · rw [PhaseCertS1Step.p1_b_pivot]
    rcases PhaseCertS1Step.p1_pivot _ _ hT with h | h <;> rw [h]
    · left; rfl
    · right; right; rfl

/-- The invariant at time `0`. -/
theorem s2_q_zero {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (i b : Fin k) :
    SQ inst r i b 0 := by
  have hc := col_zero inst r d hadm
  have h0 : r.c₀ = PlaneInstance.initialConf axes_fat ((bhagatProg.run k).at inst.pattern) rfl
      inst := hadm.1
  have hp : ∀ l, r.posAt 0 l = inst.start l := fun l => by
    show (r.c₀ l).1.1 = inst.start l
    rw [h0]; rfl
  have hph : ∀ l (y : P), (r.state 0).phase l ≠ .moving y := fun l y h => by
    simp [Assemble.PlaneEvents.ERun.state] at h
  intro j
  unfold SQj
  refine ⟨by rw [hc j]; decide, fun h => by rw [hc j] at h; exact absurd h (by decide),
    fun h => by rw [hc j] at h; exact absurd h (by decide),
    fun _ _ => ⟨hp j, fun y h => absurd h (hph j y)⟩, fun _ => by rw [hc j]; decide,
    fun hji => ⟨le_of_eq (by rw [hp j, hji]), fun y h => absurd h (hph j y)⟩⟩

/-- The *Compute* case of a robot of `horizontal move`, `align move` or `pivot`. -/
theorem s2_hi_case {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (i b : Fin k) (m s : ℕ) (σ : ℝ) (j : Fin k)
    (hc : colAt r m j = cHmove ∨ colAt r m j = cAmove ∨ colAt r m j = cPivot)
    (c2 : colAt r m j ∈ qFam → inst.start i 1 + 8 < r.posAt m j 1 ∧
      ∀ y : P, (r.state m).phase j = .moving y → inst.start i 1 + 8 < y 1)
    (hT : ¬ TwoPiv ((viewAt r m j).image fun x : P × Col => (flipX σ x.1, x.2)))
    (hcol : colAt r (s + 1) j = (gRule σ (r.posAt m j) (colAt r m j) (viewAt r m j)).1)
    (hpos : r.posAt (s + 1) j = r.posAt m j)
    (htg : ∀ y : P, (r.state (s + 1)).phase j = .moving y →
      y = (gRule σ (r.posAt m j) (colAt r m j) (viewAt r m j)).2) :
    SQj inst r i b (s + 1) j := by
  have hq : colAt r m j ∈ qFam := by rcases hc with h | h | h <;> rw [h] <;> decide
  have hhi := (c2 hq).1
  have hup := q_height σ (r.posAt m j) (colAt r m j) (viewAt r m j) hq
  have hg := s2_high σ (r.posAt m j) (colAt r m j) (viewAt r m j) hc hT
  unfold SQj
  rw [hcol]
  refine ⟨by rcases hg with e | e | e <;> rw [e] <;> decide,
    fun _ => ⟨by rw [hpos]; exact hhi, fun y hy => by rw [htg y hy]; linarith⟩,
    fun h => by rcases hg with e | e | e <;> rw [e] at h <;> exact absurd h (by decide),
    fun _ h => by
      rcases hg with e | e | e <;> rw [e] at h <;> rcases h with h | h | h <;>
        exact absurd h (by decide),
    fun _ => by rcases hg with e | e | e <;> rw [e] <;> decide,
    fun _ => ⟨by rw [hpos]; linarith, fun y hy => by rw [htg y hy]; linarith⟩⟩

/-- **One step of the invariant** for one robot. -/
theorem s2_qj_step {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (i b : Fin k)
    (htop : ∀ l, l ≠ i → inst.start l 1 < inst.start i 1) (hbi : b ≠ i) (s : ℕ)
    (hQ : ∀ m ≤ s, SQ inst r i b m) (hP : ∀ m ≤ s, S2Pre inst r i b m)
    (hsep : ∀ m ≤ s, ∀ x y : Fin k, x ≠ y → 2 ≤ dist (r.posAt m x) (r.posAt m y))
    (hnr : ∀ m ≤ s, ¬ ReadyS1 r m) (j : Fin k) : SQj inst r i b (s + 1) j := by
  unfold SQj
  rcases s2_ev inst r d hadm s j with ⟨hcol, hpos, hmv⟩ |
      ⟨m, σ, hm, -, hidle, hσ, -, hpos, hcol, hph⟩ | ⟨hcol, y, hy, hy', hq⟩ |
      ⟨hcol, y, hy, hidle, hpos⟩
  · obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hQ s le_rfl j
    refine ⟨by rw [hcol]; exact c1, fun h => ?_, fun h => ?_, fun h1 h2 => ?_,
      fun h => by rw [hcol]; exact c5 h, fun h => ?_⟩
    · rw [hcol] at h
      obtain ⟨a1, a2⟩ := c2 h
      exact ⟨by rw [hpos]; exact a1, fun y hy => a2 y ((hmv y).1 hy)⟩
    · rw [hcol] at h
      obtain ⟨a1, a2⟩ := c3 h
      exact ⟨fun y hy => a1 y ((hmv y).1 hy),
        fun hn => by rw [hpos]; exact a2 (fun y hy => hn y ((hmv y).2 hy))⟩
    · rw [hcol] at h2
      obtain ⟨a1, a2⟩ := c4 h1 h2
      exact ⟨by rw [hpos]; exact a1, fun y hy => a2 y ((hmv y).1 hy)⟩
    · obtain ⟨a1, a2⟩ := c6 h
      exact ⟨by rw [hpos]; exact a1, fun y hy => a2 y ((hmv y).1 hy)⟩
  · have hms : m ≤ s := hm.le
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hQ m hms j
    have hT := s2_notwo htop (hQ m hms) (hP m hms) (hnr m hms) j σ
    have hnm : ∀ y : P, (r.state m).phase j ≠ .moving y := fun y h => by
      rw [hidle] at h; cases h
    have htg : ∀ y : P, (r.state (s + 1)).phase j = .moving y →
        y = (gRule σ (r.posAt m j) (colAt r m j) (viewAt r m j)).2 := fun y h => by
      rw [hph] at h
      injection h with e
      exact e.symm
    have hnot : ¬ ∀ y : P, (r.state (s + 1)).phase j ≠ .moving y := fun h => h _ hph
    rcases s2_cases c1 with hc | hc | hc | hc | hc | hc | hc
    rotate_left 3
    · -- vertical move at the Look
      obtain ⟨m1, m2⟩ := PhaseCertS1Step.p1_gmove
        (PhaseCertS1Step.p1_b_vmove (flipX σ (r.posAt m j))
          ((viewAt r m j).image fun x : P × Col => (flipX σ x.1, x.2)))
      rw [← hc] at m1 m2
      rw [PhaseCertS1Step.p1_hd1, EntryRule.er_fl1] at m2
      have hhi := (c3 hc).2 hnm
      rw [hcol, m1]
      refine ⟨by decide, fun _ => ⟨by rw [hpos]; exact hhi, fun y hy => ?_⟩,
        fun h => absurd h (by decide), fun _ h => by rcases h with h | h | h <;> exact absurd h (by decide),
        fun _ => by decide, fun _ => ⟨by rw [hpos]; linarith, fun y hy => ?_⟩⟩
      · rw [htg y hy, m2]; exact hhi
      · rw [htg y hy, m2]; linarith
    · -- horizontal move at the Look
      exact s2_hi_case inst r i b m s σ j (Or.inl hc) c2 hT hcol hpos htg
    · exact s2_hi_case inst r i b m s σ j (Or.inr (Or.inl hc)) c2 hT hcol hpos htg
    · exact s2_hi_case inst r i b m s σ j (Or.inr (Or.inr hc)) c2 hT hcol hpos htg
    all_goals
      obtain ⟨hlo, hK⟩ := s2_low htop hbi (hQ m hms) (hP m hms) (hsep m hms) j σ hσ hT
        (by first | exact Or.inl hc | exact Or.inr (Or.inl hc) | exact Or.inr (Or.inr hc))
      have hc' : colAt r m j = cOff ∨ colAt r m j = cMid ∨ colAt r m j = cCand := by
        first | exact Or.inl hc | exact Or.inr (Or.inl hc) | exact Or.inr (Or.inr hc)
      rw [hcol]
      rcases hlo with ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩
      · refine ⟨by rcases hg1 with e | e | e <;> rw [e] <;> decide,
          fun h => by rcases hg1 with e | e | e <;> rw [e] at h <;> exact absurd h (by decide),
          fun h => by rcases hg1 with e | e | e <;> rw [e] at h <;> exact absurd h (by decide),
          fun h1 _ => ?_, hK, fun h => ?_⟩
        · obtain ⟨a1, -⟩ := c4 h1 hc'
          exact ⟨by rw [hpos, a1], fun y hy => by rw [htg y hy, hg2, a1]⟩
        · obtain ⟨a1, -⟩ := c6 h
          exact ⟨by rw [hpos]; exact a1, fun y hy => by rw [htg y hy, hg2]; exact a1⟩
      · rw [hg1]
        refine ⟨by decide, fun h => absurd h (by decide),
          fun _ => ⟨fun y hy => by rw [htg y hy]; exact hg2, fun h => absurd h hnot⟩,
          fun _ h => by rcases h with h | h | h <;> exact absurd h (by decide),
          fun _ => by decide, fun h => ?_⟩
        obtain ⟨a1, -⟩ := c6 h
        exact ⟨by rw [hpos]; exact a1, fun y hy => by rw [htg y hy]; linarith⟩
  · have hmv : ∀ y' : P, (r.state (s + 1)).phase j = .moving y' →
        (r.state s).phase j = .moving y' := fun y' h => by
      rw [hy'] at h; rw [hy]; exact h
    have hmin := PhaseCertS1Step.p1_seg1 hq
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hQ s le_rfl j
    refine ⟨by rw [hcol]; exact c1, fun h => ?_, fun h => ?_, fun h1 h2 => ?_,
      fun h => by rw [hcol]; exact c5 h, fun h => ?_⟩
    · rw [hcol] at h
      obtain ⟨a1, a2⟩ := c2 h
      exact ⟨lt_of_lt_of_le (lt_min a1 (a2 y hy)) hmin, fun y' h' => a2 y' (hmv y' h')⟩
    · rw [hcol] at h
      obtain ⟨a1, -⟩ := c3 h
      exact ⟨fun y' h' => a1 y' (hmv y' h'), fun hn => absurd hy' (hn y)⟩
    · rw [hcol] at h2
      obtain ⟨a1, a2⟩ := c4 h1 h2
      have hys := a2 y hy
      rw [a1, hys] at hq
      exact ⟨PhaseCertS1Step.p1_seg_same hq, fun y' h' => a2 y' (hmv y' h')⟩
    · obtain ⟨a1, a2⟩ := c6 h
      exact ⟨le_trans (le_min a1 (a2 y hy)) hmin, fun y' h' => a2 y' (hmv y' h')⟩
  · have hnm : ∀ y' : P, (r.state (s + 1)).phase j ≠ .moving y' := fun y' h => by
      rw [hidle] at h; cases h
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hQ s le_rfl j
    refine ⟨by rw [hcol]; exact c1, fun h => ?_, fun h => ?_, fun h1 h2 => ?_,
      fun h => by rw [hcol]; exact c5 h, fun h => ?_⟩
    · rw [hcol] at h
      obtain ⟨-, a2⟩ := c2 h
      exact ⟨by rw [hpos]; exact a2 y hy, fun y' h' => absurd h' (hnm y')⟩
    · rw [hcol] at h
      obtain ⟨a1, -⟩ := c3 h
      exact ⟨fun y' h' => absurd h' (hnm y'), fun _ => by rw [hpos]; exact a1 y hy⟩
    · rw [hcol] at h2
      obtain ⟨-, a2⟩ := c4 h1 h2
      exact ⟨by rw [hpos]; exact a2 y hy, fun y' h' => absurd h' (hnm y')⟩
    · obtain ⟨-, a2⟩ := c6 h
      exact ⟨by rw [hpos]; exact a2 y hy, fun y' h' => absurd h' (hnm y')⟩

/-- **The invariant on the prefix**. -/
theorem s2_q_all {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (i b : Fin k)
    (htop : ∀ l, l ≠ i → inst.start l 1 < inst.start i 1) (hbi : b ≠ i) (t : ℕ)
    (hP : ∀ s ≤ t, S2Pre inst r i b s)
    (hsep : ∀ s ≤ t, ∀ x y : Fin k, x ≠ y → 2 ≤ dist (r.posAt s x) (r.posAt s y))
    (hnr : ∀ s ≤ t, ¬ ReadyS1 r s) : ∀ s ≤ t, SQ inst r i b s := by
  have key : ∀ n, n ≤ t → ∀ m ≤ n, SQ inst r i b m := by
    intro n
    induction n with
    | zero =>
      intro _ m hm
      rw [Nat.le_zero.1 hm]
      exact s2_q_zero inst r d hadm i b
    | succ n ih =>
      intro hn m hm
      have ih' := ih (by omega)
      rcases Nat.lt_or_ge m (n + 1) with h | h
      · exact ih' m (by omega)
      · have hm' : m = n + 1 := by omega
        rw [hm']
        exact fun j => s2_qj_step inst r d hadm i b htop hbi n ih'
          (fun m hm => hP m (by omega)) (fun m hm => hsep m (by omega))
          (fun m hm => hnr m (by omega)) j
  exact fun s hs => key s hs s le_rfl

/-- one step of `S2Pre`. -/
theorem s2_step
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
    (t : ℕ) (hp : ∀ s ≤ t, Inv r s ∧ S2Pre inst r i b s) (hnr : ∀ s ≤ t, ¬ ReadyS1 r s)
    (hinv : Inv r (t + 1)) (hno : NoEntryRule r {i, b} t) :
    S2Pre inst r i b (t + 1) := by
  have _hk := hk
  have _hinj := hinj
  have _hfat := hfat
  have _hfirst := hfirst
  have _hinv := hinv
  have hsep : ∀ s ≤ t, ∀ x y : Fin k, x ≠ y → 2 ≤ dist (r.posAt s x) (r.posAt s y) :=
    fun s hs => sep_of_inv r s (hp s hs).1
  have hQ := s2_q_all inst r d hadm i b htop hbi t (fun s hs => (hp s hs).2) hsep hnr
  intro l hli hlb
  rcases s2_ev inst r d hadm t l with ⟨hcol, hpos, hmv⟩ |
      ⟨m, σ, hm, hev, hidle, hσ, -, hpos, hcol, hph⟩ | ⟨hcol, y, hy, hy', hq⟩ |
      ⟨hcol, y, hy, hidle, hpos⟩
  · obtain ⟨c1, c2, c3⟩ := (hp t le_rfl).2 l hli hlb
    exact ⟨by rw [hcol]; exact c1, by rw [hpos]; exact c2, fun y h => c3 y ((hmv y).1 h)⟩
  · have hmt : m ≤ t := hm.le
    obtain ⟨c1, c2, -⟩ := (hp m hmt).2 l hli hlb
    have hT := s2_notwo htop (hQ m hmt) ((hp m hmt).2) (hnr m hmt) l σ
    have hlab : l ∉ ({i, b} : Finset (Fin k)) := by simp [hli, hlb]
    have hoff : colAt r m l ∉ candFam ∪ pivFam := by
      rcases c1 with h | h <;> rw [h] <;> decide
    have hn := hno m hmt l hlab hev hidle hoff σ hσ
    obtain ⟨q1, q2⟩ := select_quiet (flipX σ (r.posAt m l)) (colAt r m l)
      ((viewAt r m l).image fun x : P × Col => (flipX σ x.1, x.2)) c1 (fun h => hT h.1) hn
    refine ⟨?_, by rw [hpos]; exact c2, fun y h => ?_⟩
    · rw [hcol, PhaseCertS1Step.p1_g1]
      rcases q2 with e | e
      · rw [e]; exact c1
      · rw [e]; exact Or.inr rfl
    · rw [hph] at h
      injection h with e
      rw [← e]
      show flipX σ (bRule (flipX σ (r.posAt m l)) (colAt r m l)
        ((viewAt r m l).image fun x : P × Col => (flipX σ x.1, x.2))).2 = _
      rw [q1, Bridge.fb_flip_flip hσ, c2]
  · obtain ⟨c1, c2, c3⟩ := (hp t le_rfl).2 l hli hlb
    have hys := c3 y hy
    rw [c2, hys] at hq
    exact ⟨by rw [hcol]; exact c1, PhaseCertS1Step.p1_seg_same hq,
      fun y' h => c3 y' (by rw [hy'] at h; rw [hy]; exact h)⟩
  · obtain ⟨c1, -, c3⟩ := (hp t le_rfl).2 l hli hlb
    exact ⟨by rw [hcol]; exact c1, by rw [hpos]; exact c3 y hy,
      fun y' h => by rw [hidle] at h; cases h⟩

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertS2Step
