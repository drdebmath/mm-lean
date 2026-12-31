module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore

@[expose] public section

/-!
# Mutual visibility, fat robots: helpers of an idle *Look* of a leader

Shared helpers of `Fat/Bhagat2024Fat/PhaseCertLookS1Lead` (`ld_*`) and
`PhaseCertS2LookPreLead` (`lp_*`), which each had a copy of the proofs.

| source | Lean name | status |
|---|---|---|
| helper: a point of a segment as a parameter | `ld_seg` | PROVED |
| helper: a coordinate gap above `2` gives distance above `2` | `ld_far0`, `ld_far1` | PROVED |
| helper: an idle *Look* keeps two robots separated given a clear new reservation | `ld_sep_of_clear` | PROVED |
| helper: new position and target after an idle *Look* | `ld_new` | PROVED |
| helper: `horizontal move` moves only towards a higher seen `pivot` | `ld_hm_move` | PROVED |
| helper: `vertical move` keeps the height | `ld_vm_y` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

theorem ld_seg {p T z : P} (hz : z ∈ segment ℝ p T) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ z 0 = p 0 + θ * (T 0 - p 0) ∧ z 1 = p 1 + θ * (T 1 - p 1) ∧
      (z ≠ p → 0 < θ) := by
  obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := pc_segment_parameter p T z hz
  refine ⟨θ, h0, h1, ?_, ?_, fun hne => ?_⟩
  · simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  · simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  · rcases lt_or_eq_of_le h0 with h | h
    · exact h
    · exfalso
      apply hne
      rw [← h]
      simp

theorem ld_far0 {z q : P} (h : 2 < |z 0 - q 0|) : 2 < dist z q := by
  have hd := pc_dist_sq z q
  have h4 : 4 < (z 0 - q 0) ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (z 0 - q 0)]
  nlinarith [dist_nonneg (x := z) (y := q), sq_nonneg (z 1 - q 1)]

theorem ld_far1 {z q : P} (h : 2 < |z 1 - q 1|) : 2 < dist z q := by
  have hd := pc_dist_sq z q
  have h4 : 4 < (z 1 - q 1) ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (z 1 - q 1)]
  nlinarith [dist_nonneg (x := z) (y := q), sq_nonneg (z 0 - q 0)]

/-- A *Look* of an idle robot `i` keeps `i` and `j` separated once every point of the new
reservation of `i` other than its position is more than `2` from the old reservation of `j`. -/
theorem ld_sep_of_clear {k : ℕ} {inst : PlaneInstance k} (r : Fat.Bhagat2024Fat.Stmts.Run bhagatProg k inst)
    (t : ℕ) (i j : Fin k) (hji : j ≠ i) (hev : r.ev t = .look i)
    (hidle : (r.state t).phase i = .idle) (hinv : Inv r t)
    (hcl : ∀ z ∈ res r (t + 1) i, z ≠ r.posAt t i → ∀ q ∈ res r t j, 2 < dist z q) :
    SepAt r (t + 1) i j := by
  have htgt0 : tgt r t i = r.posAt t i := by unfold tgt; rw [hidle]
  have hpos1 : r.posAt (t + 1) i = r.posAt t i := by
    have h := si_pos_mem r t i
    unfold res at h
    rw [htgt0, segment_same] at h
    exact h
  have hnlj : ¬ (r.ev t = .look j ∧ (r.state t).phase j = .idle) := by
    rintro ⟨h1, -⟩
    rw [hev] at h1
    cases h1
    exact hji rfl
  obtain ⟨hsub, hback⟩ := si_res_step r t j hnlj
  intro z hz q hq
  have hq' := hsub hq
  by_cases hzp : z = r.posAt t i
  · subst hzp
    obtain ⟨h2, hor⟩ := hinv i j (Ne.symm hji) (r.posAt t i)
      (by unfold res; rw [htgt0]; exact left_mem_segment ℝ _ _) q hq'
    refine ⟨h2, ?_⟩
    rcases hor with ⟨-, hqj⟩ | hlt
    · left
      refine ⟨hpos1.symm, ?_⟩
      rw [hback (by rw [← hqj]; exact hq)]
      exact hqj
    · exact Or.inr hlt
  · have h := hcl z hz hzp q hq'
    exact ⟨h.le, Or.inr h⟩

/-- The new position and target of a robot after its idle *Look*. -/
theorem ld_new {k : ℕ} (inst : PlaneInstance k) (r : Fat.Bhagat2024Fat.Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (i : Fin k)
    (hev : r.ev t = .look i) (hidle : (r.state t).phase i = .idle) :
    r.posAt (t + 1) i = r.posAt t i ∧ (tgt r (t + 1) i = r.posAt t i ∨
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        tgt r (t + 1) i = (gRule σ (r.posAt t i) (colAt r t i) (viewAt r t i)).2) := by
  rcases si_cases (r.state t) (r.adv t) (r.ev t) i (r.state (t + 1)) rfl with
    ⟨hc, hp⟩ | ⟨-, -, hc, hp⟩ | ⟨he, -⟩ | ⟨y, q, he, -⟩ | ⟨y, he, -⟩
  · have h1 : r.posAt (t + 1) i = r.posAt t i := (si_tgt_congr r t i hc hp).1
    refine ⟨h1, Or.inl ?_⟩
    have h2 : tgt r (t + 1) i = r.posAt (t + 1) i := by unfold tgt; rw [hp, hidle]
    rw [h2, h1]
  · have h1 : r.posAt (t + 1) i = r.posAt t i := by
      show ((r.state (t + 1)).conf i).1.1 = ((r.state t).conf i).1.1
      rw [hc]
    have hcl : colAt r (t + 1) i = colAt r t i := by
      show ((r.state (t + 1)).conf i).1.2 = ((r.state t).conf i).1.2
      rw [hc]
    obtain ⟨hp1, hc1, σ, hσ, htg⟩ := tgt_looked inst r d hadm (t + 1) i _ _ hp
    rw [hp1, hc1, h1, hcl] at htg
    exact ⟨h1, Or.inr ⟨σ, hσ, htg⟩⟩
  · rw [hev] at he; cases he
  · rw [hev] at he; cases he
  · rw [hev] at he; cases he

/-- `horizontal move` moves only towards a higher seen `pivot`. -/
theorem ld_hm_move (p : P) (O : Finset (P × Col)) (h : (hmoveRule p O).2 ≠ p) :
    ∃ x ∈ oth p O, x.2 = cPivot ∧ p 1 < x.1 1 := by
  unfold hmoveRule at h
  by_cases h1 : ((oth p O).filter (fun x => x.2 ∈ moverS1 ∧ p 1 < x.1 1)).Nonempty
  · rw [dite_eq_left h1] at h
    by_cases h2 : ∀ x ∈ (oth p O).filter (fun x => x.2 ∈ moverS1 ∧ p 1 < x.1 1), x.2 = cPivot
    · obtain ⟨x, hx⟩ := h1
      obtain ⟨hxo, -, hxy⟩ := Finset.mem_filter.1 hx
      exact ⟨x, hxo, h2 x hx, hxy⟩
    · rw [ite_eq_right h2] at h
      exact absurd rfl h
  · rw [dite_eq_right h1] at h
    split_ifs at h <;> exact absurd rfl h

/-- `vertical move` keeps the height. -/
theorem ld_vm_y (σ : ℝ) (p : P) (V : Finset (P × Col)) : (gRule σ p cVmove V).2 1 = p 1 := by
  change (flipX σ (bRule (flipX σ p) cVmove (flipO σ V)).2) 1 = p 1
  rw [flip_apply1, vmove_out]
  change (flipX σ p) 1 = p 1
  exact flip_apply1 σ p

end MobilityMatters.Survey.MutualVisibility.Shared
