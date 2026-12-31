module

public import MobilityMatters.Survey.Gathering.FcomAlg5Rule

@[expose] public section

/-!
# Algorithm 5 on the line: the *Start* phase (PIn, PAway, Band)

`proof/gathering-fcom-alg5.md` §1.  The pending displacement `rp l i` of robot `i` (what its
pending move will still add to the distance `Dst = x₁ - x₀`), and `Fv = Dst + rp 0 + rp 1`, the
distance once the pending moves end.  A *Look* changes `Fv` by `sact Dst` (`±1/2` or `0`); every
other event keeps it.
-/

namespace MobilityMatters.Survey.Gathering.FcomAlg5

open Classical MobilityMatters
open MobilityMatters.Plane hiding other
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Variants.Gathering.TwoFcomRendezvous (other other_zero other_one other_other
  other_ne eq_or_eq_other)

set_option linter.unusedSectionVars false

/-! ## The pending displacement -/

/-- The pending displacement of a phase of robot `i` at `x`. -/
noncomputable def rpOf (i : Fin 2) : LPh → ℝ → ℝ
  | .idle, _ => 0
  | .moving y, x => ori i * (y - x)
  | .looked _ cf, _ => if (cf (other i)).2 = cS then sact (sds cf i) else 0

/-- The pending displacement of robot `i`. -/
noncomputable def rp (l : LS) (i : Fin 2) : ℝ := rpOf i (l.ph i) (l.pos i)

/-- The distance once the pending moves end. -/
noncomputable def Fv (l : LS) : ℝ := Dst l + rp l 0 + rp l 1

theorem Fv_eq (l : LS) (i : Fin 2) : Fv l = Dst l + rp l i + rp l (other i) := by
  rcases fin_two' i with rfl | rfl
  · rfl
  · simp only [Fv, other_one]; ring

theorem rp_congr {l l' : LS} {i : Fin 2} (hph : l'.ph i = l.ph i) (hp : l'.pos i = l.pos i) :
    rp l' i = rp l i := by simp only [rp, hph, hp]

/-- The robot `i` holds a `Start`-snapshot at a positive oriented distance. -/
def SnapS (cf : LCF) (i : Fin 2) : Prop := (cf (other i)).2 = cS ∧ 0 < sds cf i

/-- The structural part of the *Start* phase: nobody terminated, every snapshot of `Start`
was taken at a positive oriented distance, every move is at most `1/2`. -/
def SStruct (l : LS) : Prop :=
  (∀ i, ¬ l.hal i) ∧
  (∀ i y, l.ph i = .moving y → |y - l.pos i| ≤ 1 / 2) ∧
  (∀ i τ cf, l.ph i = .looked τ cf → (cf (other i)).2 = cS → 0 < sds cf i)

/-- The state after a *Look* of robot `j`. -/
def lookS (l : LS) (j : Fin 2) (τ : ℝ) : LS :=
  { l with ph := Function.update l.ph j (.looked τ (lcur l)) }

/-- The state after a *Compute* of robot `j` on the snapshot `cf`. -/
noncomputable def compS (l : LS) (j : Fin 2) (τ : ℝ) (cf : LCF) : LS :=
  { l with col := Function.update l.col j (lcol cf j)
           ph := Function.update l.ph j (.moving (stop1 (cf j).1 (ldest cf j) τ))
           hal := Function.update l.hal j (l.hal j ∨ lhalt cf j) }

/-- The state after a progress of robot `j` to `z`. -/
def progS (l : LS) (j : Fin 2) (z : ℝ) : LS := { l with pos := Function.update l.pos j z }

/-- The state after an arrival of robot `j` at `y`. -/
def arrS (l : LS) (j : Fin 2) (y : ℝ) : LS :=
  { l with pos := Function.update l.pos j y, ph := Function.update l.ph j .idle }

/-! ## The effect of one event on `Dst` and `rp` -/

/-- The step of a *Look* of robot `j`, seeing the current configuration. -/
theorem look_eff {l : LS} {j : Fin 2} {τ : ℝ} (hj : l.ph j = .idle) :
    let l' : LS := lookS l j τ
    Dst l' = Dst l ∧ rp l' j = (if l.col (other j) = cS then sact (Dst l) else 0) ∧
      rp l' (other j) = rp l (other j) := by
  intro l'
  refine ⟨rfl, ?_, rp_congr (by simp [l', lookS]) rfl⟩
  simp only [rp, l', lookS, Function.update_self, rpOf, lcur]
  rw [sds_cur]
  rfl

theorem compute_S_eff {l : LS} {j : Fin 2} {τ : ℝ} {cf : LCF} (hI : LInv l)
    (hj : l.ph j = .looked τ cf) (hS : SnapS cf j) :
    let l' : LS := compS l j τ cf
    Dst l' = Dst l ∧ rp l' j = rp l j ∧ rp l' (other j) = rp l (other j) ∧
      l'.col j = scol (sds cf j) ∧ l'.hal j = l.hal j ∧
      l'.ph j = .moving (l.pos j + ori j * sact (sds cf j)) := by
  intro l'
  obtain ⟨hc, ht, hh⟩ := S_compute τ hS.1 hS.2
  have hcf := hI j τ cf hj
  have hcj : (cf j).1 = l.pos j := by rw [hcf]
  rw [hcj] at ht
  have hph : l'.ph j = .moving (l.pos j + ori j * sact (sds cf j)) := by
    simp only [l', compS, Function.update_self, hcj, ht]
  refine ⟨rfl, ?_, rp_congr (by simp [l', compS]) rfl, by simp [l', compS, hc], ?_, hph⟩
  · have h1 : rp l j = sact (sds cf j) := by simp [rp, hj, rpOf, hS.1]
    have h2 : rp l' j = ori j * (l.pos j + ori j * sact (sds cf j) - l.pos j) := by
      simp only [rp, hph, rpOf]; rfl
    rw [h1, h2]
    have := ori_sq j
    linear_combination (sact (sds cf j)) * this
  · show (Function.update l.hal j (l.hal j ∨ lhalt cf j)) j = l.hal j
    rw [Function.update_self]
    exact propext ⟨fun h => h.resolve_right hh, Or.inl⟩

theorem progress_eff {l : LS} {j : Fin 2} {y z : ℝ} (hj : l.ph j = .moving y) :
    let l' : LS := progS l j z
    Dst l' = Dst l + ori j * (z - l.pos j) ∧ rp l' j = ori j * (y - z) ∧
      rp l' (other j) = rp l (other j) := by
  intro l'
  refine ⟨?_, ?_, rp_congr rfl (by simp [l', progS])⟩
  · rw [Dst_eq l' j, Dst_eq l j]
    simp only [l', progS, Function.update_self, upd_self_other]
    ring
  · simp [rp, l', progS, hj, rpOf]

theorem arrive_eff {l : LS} {j : Fin 2} {y : ℝ} (hj : l.ph j = .moving y) :
    let l' : LS := arrS l j y
    Dst l' = Dst l + ori j * (y - l.pos j) ∧ rp l' j = 0 ∧
      rp l' (other j) = rp l (other j) := by
  intro l'
  refine ⟨?_, ?_, rp_congr (by simp [l', arrS]) (by simp [l', arrS])⟩
  · rw [Dst_eq l' j, Dst_eq l j]
    simp only [l', arrS, Function.update_self, upd_self_other]
    ring
  · simp [rp, l', arrS, rpOf]

theorem ori_mem_uIcc {a y z : ℝ} (j : Fin 2) (hz : z ∈ Set.uIcc a y) :
    ori j * (z - a) ∈ Set.uIcc 0 (ori j * (y - a)) ∧
      ori j * (y - z) ∈ Set.uIcc 0 (ori j * (y - a)) := by
  rw [Set.mem_uIcc] at hz ⊢
  rw [Set.mem_uIcc]
  rcases fin_two' j with rfl | rfl <;> simp only [ori, ite_true, ite_false,
    show (1 : Fin 2) ≠ 0 by decide] <;> constructor <;> rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    first | (left; constructor <;> linarith) | (right; constructor <;> linarith)

/-! ## The modes of the *Start* phase -/

/-- A phase of robot `i` in PIn: idle, moving inwards by at most `1/2`, or holding a snapshot of
`Start` beyond `2`. -/
def PInPh (l : LS) (i : Fin 2) : Prop :=
  l.ph i = .idle ∨
  (∃ y, l.ph i = .moving y ∧ -(1 / 2) ≤ ori i * (y - l.pos i) ∧ ori i * (y - l.pos i) ≤ 0) ∨
  (∃ τ cf, l.ph i = .looked τ cf ∧ (cf (other i)).2 = cS ∧ 2 < sds cf i)

/-- **PIn**: both `Start`, `Dst > 1`, `Fv > 1`, only inward moves pending. -/
def PIn (l : LS) : Prop :=
  (∀ i, ¬ l.hal i) ∧ (∀ i, l.col i = cS) ∧ 1 < Dst l ∧ 1 < Fv l ∧ ∀ i, PInPh l i

/-- A phase of robot `i` in PAway. -/
def PAwPh (l : LS) (i : Fin 2) : Prop :=
  l.ph i = .idle ∨
  (∃ y, l.ph i = .moving y ∧ 0 ≤ ori i * (y - l.pos i) ∧ ori i * (y - l.pos i) ≤ 1 / 2) ∨
  (∃ τ cf, l.ph i = .looked τ cf ∧ (cf (other i)).2 = cS ∧ 0 < sds cf i ∧ sds cf i ≤ 1)

/-- **PAway**: both `Start`, `Dst > 0`, `Fv ≤ 2`, only outward moves pending. -/
def PAway (l : LS) : Prop :=
  (∀ i, ¬ l.hal i) ∧ (∀ i, l.col i = cS) ∧ 0 < Dst l ∧ Fv l ≤ 2 ∧ ∀ i, PAwPh l i

/-- Robot `i` has a non-zero pending move. -/
def Nz (l : LS) (i : Fin 2) : Prop :=
  (∃ y, l.ph i = .moving y ∧ y ≠ l.pos i) ∨
  (∃ τ cf, l.ph i = .looked τ cf ∧ (cf (other i)).2 = cS ∧ ¬ (1 < sds cf i ∧ sds cf i ≤ 2))

/-- A phase of robot `i` in Band. -/
def BPh (l : LS) (i : Fin 2) : Prop :=
  l.ph i = .idle ∨ (∃ y, l.ph i = .moving y ∧ |y - l.pos i| ≤ 1 / 2) ∨
  (∃ τ cf, l.ph i = .looked τ cf ∧ (((cf (other i)).2 = cS ∧ 0 < sds cf i) ∨
    ((cf (other i)).2 = cR ∧ (cf (other i)).1 = l.pos (other i) ∧ l.col (other i) = cR ∧
      ∀ k, ¬ Nz l k)))

/-- **Band**: `Dst, Fv ∈ (1, 2]`, at most one robot with a non-zero pending move, and it does
not show `Ready`; a snapshot of `Ready` was taken at the current positions, nobody has a
non-zero pending move, and the other robot still shows `Ready`. -/
def Band (l : LS) : Prop :=
  (∀ i, ¬ l.hal i) ∧ (∀ i, l.col i = cS ∨ l.col i = cR) ∧ 1 < Dst l ∧ Dst l ≤ 2 ∧ 1 < Fv l ∧
    Fv l ≤ 2 ∧ (∀ i, BPh l i) ∧ ¬ (Nz l 0 ∧ Nz l 1) ∧ (∀ i, l.col i = cR → ¬ Nz l i)

theorem rp_PIn {l : LS} {i : Fin 2} (h : PInPh l i) : -(1 / 2) ≤ rp l i ∧ rp l i ≤ 0 := by
  rcases h with h | ⟨y, h, h1, h2⟩ | ⟨τ, cf, h, hS, hd⟩ <;> simp only [rp, h, rpOf]
  · norm_num
  · exact ⟨h1, h2⟩
  · rw [if_pos hS]; simp only [sact]; rw [if_neg (by linarith), if_pos hd]; norm_num

theorem rp_PAw {l : LS} {i : Fin 2} (h : PAwPh l i) : 0 ≤ rp l i ∧ rp l i ≤ 1 / 2 := by
  rcases h with h | ⟨y, h, h1, h2⟩ | ⟨τ, cf, h, hS, hd, hd1⟩ <;> simp only [rp, h, rpOf]
  · norm_num
  · exact ⟨h1, h2⟩
  · rw [if_pos hS]; simp only [sact]; rw [if_pos hd1]; norm_num

theorem abs_of_ori {i : Fin 2} {a : ℝ} (h : |ori i * a| ≤ 1 / 2) : |a| ≤ 1 / 2 := by
  rwa [abs_mul, abs_ori, one_mul] at h

theorem rp_zero_of_not_Nz {l : LS} {i : Fin 2} (hb : BPh l i) (hn : ¬ Nz l i) : rp l i = 0 := by
  rcases hb with h | ⟨y, h, -⟩ | ⟨τ, cf, h, ⟨hS, hd⟩ | ⟨hR, -⟩⟩ <;> simp only [rp, h, rpOf]
  · by_cases hy : y = l.pos i
    · simp [hy]
    · exact absurd (Or.inl ⟨y, h, hy⟩) hn
  · rw [if_pos hS]
    by_cases hb : 1 < sds cf i ∧ sds cf i ≤ 2
    · simp only [sact]; rw [if_neg (by linarith [hb.1]), if_neg (by linarith [hb.2])]
    · exact absurd (Or.inr ⟨τ, cf, h, hS, hb⟩) hn
  · rw [if_neg (by rw [hR]; decide)]

/-- In Band the distance once the pending moves end is the distance plus the pending move of
the robot with a non-zero one (if any). -/
theorem Fv_band {l : LS} (hB : ∀ i, BPh l i) {j : Fin 2} (hn : ¬ Nz l (other j)) :
    Fv l = Dst l + rp l j := by
  rw [Fv_eq l j, rp_zero_of_not_Nz (hB (other j)) hn, add_zero]

/-! ## The steps, event by event -/

section StepsEq

variable {u₀ e : P} (he : ‖e‖ = 1)
include he

/-- **The step cases with the named states.** -/
theorem lstep_cases' (l : LS) (adv : PlaneAdv 2) (ev : Ev 2 P) :
    lstep u₀ e l adv ev = l ∨
    (∃ j, ev = .look j ∧ ¬ l.hal j ∧ l.ph j = .idle ∧ lstep u₀ e l adv ev = lookS l j (adv.travel j)) ∨
    (∃ j τ cf, ev = .compute j ∧ ¬ l.hal j ∧ l.ph j = .looked τ cf ∧
      lstep u₀ e l adv ev = compS l j τ cf) ∨
    (∃ j y z, ¬ l.hal j ∧ l.ph j = .moving y ∧ z ∈ Set.uIcc (l.pos j) y ∧
      lstep u₀ e l adv ev = progS l j z) ∨
    (∃ j y, ev = .arrive j ∧ ¬ l.hal j ∧ l.ph j = .moving y ∧ lstep u₀ e l adv ev = arrS l j y) :=
  lstep_cases he l adv ev

theorem lstep_look_eq {l : LS} {adv : PlaneAdv 2} {j : Fin 2} (hn : ¬ l.hal j)
    (hj : l.ph j = .idle) : lstep u₀ e l adv (.look j) = lookS l j (adv.travel j) := by
  unfold lstep
  rw [if_neg (by rintro ⟨k, hk, hk'⟩; injection hk with hk; subst hk; exact hn hk')]
  simp [lstep0, hj, lookS]; rfl

theorem lstep_compute_eq {l : LS} {adv : PlaneAdv 2} {j : Fin 2} {τ : ℝ} {cf : LCF}
    (hn : ¬ l.hal j) (hj : l.ph j = .looked τ cf) :
    lstep u₀ e l adv (.compute j) = compS l j τ cf := by
  unfold lstep
  rw [if_neg (by rintro ⟨k, hk, hk'⟩; injection hk with hk; subst hk; exact hn hk')]
  simp [lstep0, hj, compS]

theorem lstep_arrive_eq {l : LS} {adv : PlaneAdv 2} {j : Fin 2} {y : ℝ}
    (hn : ¬ l.hal j) (hj : l.ph j = .moving y) :
    lstep u₀ e l adv (.arrive j) = arrS l j y := by
  unfold lstep
  rw [if_neg (by rintro ⟨k, hk, hk'⟩; injection hk with hk; subst hk; exact hn hk')]
  simp [lstep0, hj, arrS]

end StepsEq

theorem lookS_other (l : LS) (j : Fin 2) (τ : ℝ) :
    (lookS l j τ).ph (other j) = l.ph (other j) := by simp [lookS]
theorem compS_other_ph (l : LS) (j : Fin 2) (τ : ℝ) (cf : LCF) :
    (compS l j τ cf).ph (other j) = l.ph (other j) := by simp [compS]
theorem compS_other_col (l : LS) (j : Fin 2) (τ : ℝ) (cf : LCF) :
    (compS l j τ cf).col (other j) = l.col (other j) := by simp [compS]
theorem compS_other_hal (l : LS) (j : Fin 2) (τ : ℝ) (cf : LCF) :
    (compS l j τ cf).hal (other j) = l.hal (other j) := by simp [compS]
theorem progS_other (l : LS) (j : Fin 2) (z : ℝ) :
    (progS l j z).pos (other j) = l.pos (other j) := by simp [progS]
theorem arrS_other_pos (l : LS) (j : Fin 2) (y : ℝ) :
    (arrS l j y).pos (other j) = l.pos (other j) := by simp [arrS]
theorem arrS_other_ph (l : LS) (j : Fin 2) (y : ℝ) :
    (arrS l j y).ph (other j) = l.ph (other j) := by simp [arrS]

theorem PInPh_congr {l l' : LS} {i : Fin 2} (h : PInPh l i) (hph : l'.ph i = l.ph i)
    (hp : l'.pos i = l.pos i) : PInPh l' i := by
  unfold PInPh at h ⊢; rw [hph, hp]; exact h

theorem PAwPh_congr {l l' : LS} {i : Fin 2} (h : PAwPh l i) (hph : l'.ph i = l.ph i)
    (hp : l'.pos i = l.pos i) : PAwPh l' i := by
  unfold PAwPh at h ⊢; rw [hph, hp]; exact h

theorem Nz_congr {l l' : LS} {i : Fin 2} (hph : l'.ph i = l.ph i) (hp : l'.pos i = l.pos i) :
    Nz l' i ↔ Nz l i := by
  unfold Nz; rw [hph, hp]

theorem sact_gt2 {d : ℝ} (h : 2 < d) : sact d = -(1 / 2) := by
  simp only [sact]; rw [if_neg (by linarith), if_pos h]
theorem sact_le1 {d : ℝ} (h : d ≤ 1) : sact d = 1 / 2 := by simp only [sact]; rw [if_pos h]
theorem sact_band {d : ℝ} (h1 : 1 < d) (h2 : d ≤ 2) : sact d = 0 := by
  simp only [sact]; rw [if_neg (by linarith), if_neg (by linarith)]
theorem scol_gt2 {d : ℝ} (h : 2 < d) : scol d = cS := by
  simp only [scol]; rw [if_neg (by linarith), if_pos h]
theorem scol_le1 {d : ℝ} (h : d ≤ 1) : scol d = cS := by simp only [scol]; rw [if_pos h]
theorem scol_band {d : ℝ} (h1 : 1 < d) (h2 : d ≤ 2) : scol d = cR := by
  simp only [scol]; rw [if_neg (by linarith), if_neg (by linarith)]

/-! ### PIn -/

theorem pin_look {l : LS} {j : Fin 2} (τ : ℝ) (hP : PIn l) (hj : l.ph j = .idle) :
    (PIn (lookS l j τ) ∧ Fv (lookS l j τ) = Fv l - 1 / 2) ∨ Band (lookS l j τ) := by
  obtain ⟨hh, hc, hD, hF, hph⟩ := hP
  obtain ⟨eD, ej, eo⟩ := look_eff (τ := τ) hj
  have hrj : rp l j = 0 := by simp [rp, hj, rpOf]
  have hro := rp_PIn (hph (other j))
  have hco : l.col (other j) = cS := hc _
  rw [if_pos hco] at ej
  have hF' : Fv (lookS l j τ) = Fv l + sact (Dst l) := by
    rw [Fv_eq _ j, Fv_eq l j, eD, ej, eo, hrj]; ring
  have hFl : Fv l = Dst l + rp l (other j) := by rw [Fv_eq l j, hrj, add_zero]
  by_cases h2 : 2 < Dst l
  · left
    rw [sact_gt2 h2] at hF'
    refine ⟨⟨hh, hc, by rw [show Dst (lookS l j τ) = Dst l from eD]; exact hD, by linarith,
      fun i => ?_⟩, by rw [hF']; ring⟩
    by_cases hij : i = j
    · subst hij
      exact Or.inr (Or.inr ⟨τ, lcur l, by simp [lookS], hco, by rw [sds_cur]; exact h2⟩)
    · obtain rfl : i = other j := other_eq_iff.1 hij
      exact PInPh_congr (hph _) (lookS_other l j τ) rfl
  · right
    have hb : sact (Dst l) = 0 := sact_band hD (le_of_not_gt h2)
    rw [hb, add_zero] at hF'
    refine ⟨hh, fun i => Or.inl (hc i), by rw [eD]; exact hD, by rw [eD]; linarith,
      by rw [hF']; exact hF, by rw [hF']; linarith [hro.2], fun i => ?_, ?_, ?_⟩
    · by_cases hij : i = j
      · subst hij
        exact Or.inr (Or.inr ⟨τ, lcur l, by simp [lookS], Or.inl ⟨hco, by
          rw [sds_cur]; linarith⟩⟩)
      · obtain rfl : i = other j := other_eq_iff.1 hij
        have h := PInPh_congr (hph (other j)) (lookS_other l j τ) rfl
        rcases h with h | ⟨y, h, h1, h2⟩ | ⟨τ', cf, h, hS, hd⟩
        · exact Or.inl h
        · refine Or.inr (Or.inl ⟨y, h, abs_of_ori (i := other j) ?_⟩)
          rw [abs_le]; constructor <;> simp only [lookS] at h1 h2 ⊢ <;> linarith
        · exact Or.inr (Or.inr ⟨τ', cf, h, Or.inl ⟨hS, by linarith⟩⟩)
    · intro ⟨h0, h1⟩
      have hnz : ¬ Nz (lookS l j τ) j := by
        rintro (⟨y, h, -⟩ | ⟨τ', cf, h, -, hb'⟩)
        · simp [lookS] at h
        · simp only [lookS, Function.update_self, LPh.looked.injEq] at h
          obtain ⟨-, rfl⟩ := h
          rw [sds_cur] at hb'
          exact hb' ⟨hD, le_of_not_gt h2⟩
      rcases fin_two' j with rfl | rfl
      · exact hnz h0
      · exact hnz h1
    · intro i hi; rw [show (lookS l j τ).col = l.col from rfl, hc i] at hi
      exact absurd hi (by decide)

theorem pin_compute {l : LS} {j : Fin 2} {τ : ℝ} {cf : LCF} (hI : LInv l) (hP : PIn l)
    (hj : l.ph j = .looked τ cf) : PIn (compS l j τ cf) ∧ Fv (compS l j τ cf) = Fv l := by
  obtain ⟨hh, hc, hD, hF, hph⟩ := hP
  have hS : (cf (other j)).2 = cS ∧ 2 < sds cf j := by
    rcases hph j with h | ⟨y, h, -⟩ | ⟨τ', cf', h, hS, hd⟩ <;> rw [hj] at h
    · cases h
    · cases h
    · simp only [LPh.looked.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hS, hd⟩
  obtain ⟨eD, ej, eo, ecol, ehal, eph⟩ := compute_S_eff hI hj ⟨hS.1, by linarith [hS.2]⟩
  have hFe : Fv (compS l j τ cf) = Fv l := by rw [Fv_eq _ j, Fv_eq l j, eD, ej, eo]
  refine ⟨⟨fun i => ?_, fun i => ?_, by rw [eD]; exact hD, by rw [hFe]; exact hF, fun i => ?_⟩, hFe⟩
  · by_cases hij : i = j
    · subst hij; rw [ehal]; exact hh i
    · obtain rfl : i = other j := other_eq_iff.1 hij; rw [compS_other_hal]; exact hh _
  · by_cases hij : i = j
    · subst hij; rw [ecol, scol_gt2 hS.2]
    · obtain rfl : i = other j := other_eq_iff.1 hij; rw [compS_other_col]; exact hc _
  · by_cases hij : i = j
    · subst hij
      refine Or.inr (Or.inl ⟨_, eph, ?_⟩)
      rw [sact_gt2 hS.2]
      have := ori_sq i
      simp only [compS]
      constructor <;> nlinarith
    · obtain rfl : i = other j := other_eq_iff.1 hij
      exact PInPh_congr (hph _) (compS_other_ph l j τ cf) rfl

theorem pin_progress {l : LS} {j : Fin 2} {y z : ℝ} (hP : PIn l) (hj : l.ph j = .moving y)
    (hz : z ∈ Set.uIcc (l.pos j) y) : PIn (progS l j z) ∧ Fv (progS l j z) = Fv l := by
  obtain ⟨hh, hc, hD, hF, hph⟩ := hP
  obtain ⟨eD, ej, eo⟩ := progress_eff (z := z) hj
  have hrj : rp l j = ori j * (y - l.pos j) := by simp [rp, hj, rpOf]
  have hro := rp_PIn (hph (other j))
  have hrj' := rp_PIn (hph j)
  obtain ⟨h1, h2⟩ := ori_mem_uIcc j hz
  have hFe : Fv (progS l j z) = Fv l := by
    rw [Fv_eq _ j, Fv_eq l j, eD, ej, eo, hrj]; ring
  rw [hrj] at hrj'
  rw [Set.mem_uIcc] at h1 h2
  refine ⟨⟨hh, hc, ?_, by rw [hFe]; exact hF, fun i => ?_⟩, hFe⟩
  · rw [eD]
    have hFl := Fv_eq l j
    rw [hrj] at hFl
    rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> linarith [hro.2]
  · by_cases hij : i = j
    · subst hij
      refine Or.inr (Or.inl ⟨y, by simp [progS, hj], ?_⟩)
      simp only [progS, Function.update_self]
      rcases h2 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> constructor <;> linarith [hrj'.1, hrj'.2]
    · obtain rfl : i = other j := other_eq_iff.1 hij
      exact PInPh_congr (hph _) rfl (progS_other l j z)

theorem pin_arrive {l : LS} {j : Fin 2} {y : ℝ} (hP : PIn l) (hj : l.ph j = .moving y) :
    PIn (arrS l j y) ∧ Fv (arrS l j y) = Fv l := by
  obtain ⟨hh, hc, hD, hF, hph⟩ := hP
  obtain ⟨eD, ej, eo⟩ := arrive_eff hj
  have hrj : rp l j = ori j * (y - l.pos j) := by simp [rp, hj, rpOf]
  have hro := rp_PIn (hph (other j))
  have hFe : Fv (arrS l j y) = Fv l := by
    rw [Fv_eq _ j, Fv_eq l j, eD, ej, eo, hrj]; ring
  refine ⟨⟨hh, hc, ?_, by rw [hFe]; exact hF, fun i => ?_⟩, hFe⟩
  · rw [eD]
    have hFl := Fv_eq l j
    rw [hrj] at hFl
    linarith [hro.2]
  · by_cases hij : i = j
    · subst hij; exact Or.inl (by simp [arrS])
    · obtain rfl : i = other j := other_eq_iff.1 hij
      exact PInPh_congr (hph _) (arrS_other_ph l j y) (arrS_other_pos l j y)

/-! ### PAway -/

theorem paw_look {l : LS} {j : Fin 2} (τ : ℝ) (hP : PAway l) (hj : l.ph j = .idle) :
    (PAway (lookS l j τ) ∧ Fv (lookS l j τ) = Fv l + 1 / 2) ∨ Band (lookS l j τ) := by
  obtain ⟨hh, hc, hD, hF, hph⟩ := hP
  obtain ⟨eD, ej, eo⟩ := look_eff (τ := τ) hj
  have hrj : rp l j = 0 := by simp [rp, hj, rpOf]
  have hro := rp_PAw (hph (other j))
  have hco : l.col (other j) = cS := hc _
  rw [if_pos hco] at ej
  have hF' : Fv (lookS l j τ) = Fv l + sact (Dst l) := by
    rw [Fv_eq _ j, Fv_eq l j, eD, ej, eo, hrj]; ring
  have hFl : Fv l = Dst l + rp l (other j) := by rw [Fv_eq l j, hrj, add_zero]
  have hD2 : Dst l ≤ 2 := by linarith [hro.1]
  by_cases h1 : Dst l ≤ 1
  · left
    rw [sact_le1 h1] at hF'
    refine ⟨⟨hh, hc, by rw [show Dst (lookS l j τ) = Dst l from eD]; exact hD, by linarith [hro.2],
      fun i => ?_⟩, hF'⟩
    by_cases hij : i = j
    · subst hij
      exact Or.inr (Or.inr ⟨τ, lcur l, by simp [lookS], hco, by rw [sds_cur]; exact hD,
        by rw [sds_cur]; exact h1⟩)
    · obtain rfl : i = other j := other_eq_iff.1 hij
      exact PAwPh_congr (hph _) (lookS_other l j τ) rfl
  · right
    have hb : sact (Dst l) = 0 := sact_band (lt_of_not_ge h1) hD2
    rw [hb, add_zero] at hF'
    refine ⟨hh, fun i => Or.inl (hc i), by rw [eD]; linarith, by rw [eD]; exact hD2,
      by rw [hF']; linarith [hro.1], by rw [hF']; exact hF, fun i => ?_, ?_, ?_⟩
    · by_cases hij : i = j
      · subst hij
        exact Or.inr (Or.inr ⟨τ, lcur l, by simp [lookS], Or.inl ⟨hco, by
          rw [sds_cur]; linarith⟩⟩)
      · obtain rfl : i = other j := other_eq_iff.1 hij
        have h := PAwPh_congr (hph (other j)) (lookS_other l j τ) rfl
        rcases h with h | ⟨y, h, h1, h2⟩ | ⟨τ', cf, h, hS, hd, -⟩
        · exact Or.inl h
        · refine Or.inr (Or.inl ⟨y, h, abs_of_ori (i := other j) ?_⟩)
          rw [abs_le]; constructor <;> simp only [lookS] at h1 h2 ⊢ <;> linarith
        · exact Or.inr (Or.inr ⟨τ', cf, h, Or.inl ⟨hS, hd⟩⟩)
    · intro ⟨h0, h1'⟩
      have hnz : ¬ Nz (lookS l j τ) j := by
        rintro (⟨y, h, -⟩ | ⟨τ', cf, h, -, hb'⟩)
        · simp [lookS] at h
        · simp only [lookS, Function.update_self, LPh.looked.injEq] at h
          obtain ⟨-, rfl⟩ := h
          rw [sds_cur] at hb'
          exact hb' ⟨lt_of_not_ge h1, hD2⟩
      rcases fin_two' j with rfl | rfl
      · exact hnz h0
      · exact hnz h1'
    · intro i hi; rw [show (lookS l j τ).col = l.col from rfl, hc i] at hi
      exact absurd hi (by decide)

theorem paw_compute {l : LS} {j : Fin 2} {τ : ℝ} {cf : LCF} (hI : LInv l) (hP : PAway l)
    (hj : l.ph j = .looked τ cf) : PAway (compS l j τ cf) ∧ Fv (compS l j τ cf) = Fv l := by
  obtain ⟨hh, hc, hD, hF, hph⟩ := hP
  have hS : (cf (other j)).2 = cS ∧ 0 < sds cf j ∧ sds cf j ≤ 1 := by
    rcases hph j with h | ⟨y, h, -⟩ | ⟨τ', cf', h, hS, hd, hd1⟩ <;> rw [hj] at h
    · cases h
    · cases h
    · simp only [LPh.looked.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hS, hd, hd1⟩
  obtain ⟨eD, ej, eo, ecol, ehal, eph⟩ := compute_S_eff hI hj ⟨hS.1, hS.2.1⟩
  have hFe : Fv (compS l j τ cf) = Fv l := by rw [Fv_eq _ j, Fv_eq l j, eD, ej, eo]
  refine ⟨⟨fun i => ?_, fun i => ?_, by rw [eD]; exact hD, by rw [hFe]; exact hF, fun i => ?_⟩, hFe⟩
  · by_cases hij : i = j
    · subst hij; rw [ehal]; exact hh i
    · obtain rfl : i = other j := other_eq_iff.1 hij; rw [compS_other_hal]; exact hh _
  · by_cases hij : i = j
    · subst hij; rw [ecol, scol_le1 hS.2.2]
    · obtain rfl : i = other j := other_eq_iff.1 hij; rw [compS_other_col]; exact hc _
  · by_cases hij : i = j
    · subst hij
      refine Or.inr (Or.inl ⟨_, eph, ?_⟩)
      rw [sact_le1 hS.2.2]
      have := ori_sq i
      simp only [compS]
      constructor <;> nlinarith
    · obtain rfl : i = other j := other_eq_iff.1 hij
      exact PAwPh_congr (hph _) (compS_other_ph l j τ cf) rfl

theorem paw_progress {l : LS} {j : Fin 2} {y z : ℝ} (hP : PAway l) (hj : l.ph j = .moving y)
    (hz : z ∈ Set.uIcc (l.pos j) y) : PAway (progS l j z) ∧ Fv (progS l j z) = Fv l := by
  obtain ⟨hh, hc, hD, hF, hph⟩ := hP
  obtain ⟨eD, ej, eo⟩ := progress_eff (z := z) hj
  have hrj : rp l j = ori j * (y - l.pos j) := by simp [rp, hj, rpOf]
  have hrj' := rp_PAw (hph j)
  obtain ⟨h1, h2⟩ := ori_mem_uIcc j hz
  have hFe : Fv (progS l j z) = Fv l := by
    rw [Fv_eq _ j, Fv_eq l j, eD, ej, eo, hrj]; ring
  rw [hrj] at hrj'
  rw [Set.mem_uIcc] at h1 h2
  refine ⟨⟨hh, hc, ?_, by rw [hFe]; exact hF, fun i => ?_⟩, hFe⟩
  · rw [eD]
    rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> linarith [hrj'.1]
  · by_cases hij : i = j
    · subst hij
      refine Or.inr (Or.inl ⟨y, by simp [progS, hj], ?_⟩)
      simp only [progS, Function.update_self]
      rcases h2 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> constructor <;> linarith [hrj'.1, hrj'.2]
    · obtain rfl : i = other j := other_eq_iff.1 hij
      exact PAwPh_congr (hph _) rfl (progS_other l j z)

theorem paw_arrive {l : LS} {j : Fin 2} {y : ℝ} (hP : PAway l) (hj : l.ph j = .moving y) :
    PAway (arrS l j y) ∧ Fv (arrS l j y) = Fv l := by
  obtain ⟨hh, hc, hD, hF, hph⟩ := hP
  obtain ⟨eD, ej, eo⟩ := arrive_eff hj
  have hrj : rp l j = ori j * (y - l.pos j) := by simp [rp, hj, rpOf]
  have hrj' := rp_PAw (hph j)
  have hFe : Fv (arrS l j y) = Fv l := by
    rw [Fv_eq _ j, Fv_eq l j, eD, ej, eo, hrj]; ring
  rw [hrj] at hrj'
  refine ⟨⟨hh, hc, by rw [eD]; linarith [hrj'.1], by rw [hFe]; exact hF, fun i => ?_⟩, hFe⟩
  by_cases hij : i = j
  · subst hij; exact Or.inl (by simp [arrS])
  · obtain rfl : i = other j := other_eq_iff.1 hij
    exact PAwPh_congr (hph _) (arrS_other_ph l j y) (arrS_other_pos l j y)

/-! ### Band -/

theorem BPh_transfer {l l' : LS} {i : Fin 2} (h : BPh l i) (hph : l'.ph i = l.ph i)
    (hp : l'.pos i = l.pos i) (hpo : l'.pos (other i) = l.pos (other i))
    (hco : l.col (other i) = cR → l'.col (other i) = cR)
    (hNz : (∀ k, ¬ Nz l k) → ∀ k, ¬ Nz l' k) : BPh l' i := by
  unfold BPh at h ⊢
  rw [hph, hp, hpo]
  rcases h with h | h | ⟨τ, cf, h, h1 | ⟨h2, h3, h4, h5⟩⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨τ, cf, h, Or.inl h1⟩)
  · exact Or.inr (Or.inr ⟨τ, cf, h, Or.inr ⟨h2, h3, hco h4, hNz h5⟩⟩)

theorem not_Nz_moving_self {l : LS} {i : Fin 2} (h : l.ph i = .moving (l.pos i)) : ¬ Nz l i := by
  rintro (⟨y, h', hy⟩ | ⟨τ, cf, h', -⟩) <;> rw [h] at h'
  · simp only [LPh.moving.injEq] at h'; exact hy h'.symm
  · cases h'

theorem band_look {l : LS} {j : Fin 2} (τ : ℝ) (hB : Band l) (hj : l.ph j = .idle) :
    Band (lookS l j τ) := by
  obtain ⟨hh, hc, hD1, hD2, hF1, hF2, hph, hnn, hcr⟩ := hB
  obtain ⟨eD, ej, eo⟩ := look_eff (τ := τ) hj
  have hrj : rp l j = 0 := by simp [rp, hj, rpOf]
  have hsb : sact (Dst l) = 0 := sact_band hD1 hD2
  have hrj' : rp (lookS l j τ) j = 0 := by rw [ej]; split_ifs <;> simp [hsb]
  have hFe : Fv (lookS l j τ) = Fv l := by rw [Fv_eq _ j, Fv_eq l j, eD, hrj', eo, hrj]
  have hnzj : ¬ Nz (lookS l j τ) j := by
    rintro (⟨y, h, -⟩ | ⟨τ', cf, h, -, hb'⟩)
    · simp [lookS] at h
    · simp only [lookS, Function.update_self, LPh.looked.injEq] at h
      obtain ⟨-, rfl⟩ := h
      rw [sds_cur] at hb'
      exact hb' ⟨hD1, hD2⟩
  have hnzo : Nz (lookS l j τ) (other j) ↔ Nz l (other j) := Nz_congr (lookS_other l j τ) rfl
  refine ⟨hh, hc, by rw [eD]; exact hD1, by rw [eD]; exact hD2, by rw [hFe]; exact hF1,
    by rw [hFe]; exact hF2, fun i => ?_, ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij
      refine Or.inr (Or.inr ⟨τ, lcur l, by simp [lookS], ?_⟩)
      rcases hc (other i) with hco | hco
      · exact Or.inl ⟨hco, by rw [sds_cur]; linarith⟩
      · refine Or.inr ⟨hco, rfl, hco, fun k => ?_⟩
        by_cases hk : k = i
        · subst hk; exact hnzj
        · obtain rfl : k = other i := other_eq_iff.1 hk
          rw [hnzo]; exact hcr _ hco
    · obtain rfl : i = other j := other_eq_iff.1 hij
      refine BPh_transfer (hph _) (lookS_other l j τ) rfl (by simp [lookS])
        (fun h => by simpa [lookS] using h) (fun hall k => ?_)
      by_cases hk : k = j
      · subst hk; exact hnzj
      · obtain rfl : k = other j := other_eq_iff.1 hk
        rw [hnzo]; exact hall _
  · rintro ⟨h0, h1⟩
    rcases fin_two' j with rfl | rfl
    · exact hnzj h0
    · exact hnzj h1
  · intro i hi
    by_cases hij : i = j
    · subst hij; exact hnzj
    · obtain rfl : i = other j := other_eq_iff.1 hij
      rw [hnzo]; exact hcr _ hi

theorem band_compute_S {l : LS} {j : Fin 2} {τ : ℝ} {cf : LCF} (hI : LInv l) (hB : Band l)
    (hj : l.ph j = .looked τ cf) (hS : (cf (other j)).2 = cS) : Band (compS l j τ cf) := by
  obtain ⟨hh, hc, hD1, hD2, hF1, hF2, hph, hnn, hcr⟩ := hB
  have hsds : 0 < sds cf j := by
    rcases hph j with h | ⟨y, h, -⟩ | ⟨τ', cf', h, ⟨-, hd⟩ | ⟨hR, -⟩⟩ <;> rw [hj] at h
    · cases h
    · cases h
    · simp only [LPh.looked.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact hd
    · simp only [LPh.looked.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rw [hS] at hR
      exact absurd hR (by decide)
  obtain ⟨eD, ej, eo, ecol, ehal, eph⟩ := compute_S_eff hI hj ⟨hS, hsds⟩
  have hFe : Fv (compS l j τ cf) = Fv l := by rw [Fv_eq _ j, Fv_eq l j, eD, ej, eo]
  have hnzo : Nz (compS l j τ cf) (other j) ↔ Nz l (other j) :=
    Nz_congr (compS_other_ph l j τ cf) rfl
  have hpj : (compS l j τ cf).pos j = l.pos j := rfl
  have hhal : ∀ i, ¬ (compS l j τ cf).hal i := by
    intro i
    by_cases hij : i = j
    · subst hij; rw [ehal]; exact hh i
    · obtain rfl : i = other j := other_eq_iff.1 hij; rw [compS_other_hal]; exact hh _
  have hBphj : BPh (compS l j τ cf) j := by
    refine Or.inr (Or.inl ⟨_, eph, ?_⟩)
    rw [show l.pos j + ori j * sact (sds cf j) - (compS l j τ cf).pos j =
      ori j * sact (sds cf j) by rw [hpj]; ring, abs_mul, abs_ori, one_mul]
    exact sact_abs _
  by_cases hband : 1 < sds cf j ∧ sds cf j ≤ 2
  · -- turns `Ready` and stays
    have hsa : sact (sds cf j) = 0 := sact_band hband.1 hband.2
    have hnzj : ¬ Nz (compS l j τ cf) j := by
      apply not_Nz_moving_self; rw [eph, hsa, mul_zero, add_zero]; rfl
    refine ⟨hhal, fun i => ?_, by rw [eD]; exact hD1, by rw [eD]; exact hD2, by rw [hFe]; exact hF1,
      by rw [hFe]; exact hF2, fun i => ?_, ?_, ?_⟩
    · by_cases hij : i = j
      · subst hij; rw [ecol, scol_band hband.1 hband.2]; exact Or.inr rfl
      · obtain rfl : i = other j := other_eq_iff.1 hij; rw [compS_other_col]; exact hc _
    · by_cases hij : i = j
      · subst hij; exact hBphj
      · obtain rfl : i = other j := other_eq_iff.1 hij
        refine BPh_transfer (hph _) (compS_other_ph l j τ cf) rfl rfl
          (fun _ => by rw [other_other, ecol, scol_band hband.1 hband.2]) (fun hall k => ?_)
        by_cases hk : k = j
        · subst hk; exact hnzj
        · obtain rfl : k = other j := other_eq_iff.1 hk
          rw [hnzo]; exact hall _
    · rintro ⟨h0, h1⟩
      rcases fin_two' j with rfl | rfl
      · exact hnzj h0
      · exact hnzj h1
    · intro i hi
      by_cases hij : i = j
      · subst hij; exact hnzj
      · obtain rfl : i = other j := other_eq_iff.1 hij
        rw [compS_other_col] at hi; rw [hnzo]; exact hcr _ hi
  · -- the robot with the non-zero move
    have hnzj : Nz l j := Or.inr ⟨τ, cf, hj, hS, hband⟩
    have hno : ¬ Nz l (other j) := by
      intro h; rcases fin_two' j with rfl | rfl
      · exact hnn ⟨hnzj, h⟩
      · exact hnn ⟨h, hnzj⟩
    have hcolS : scol (sds cf j) = cS := by
      simp only [scol]; split_ifs with h1 h2
      · rfl
      · rfl
      · exact absurd ⟨lt_of_not_ge h1, le_of_not_gt h2⟩ hband
    refine ⟨hhal, fun i => ?_, by rw [eD]; exact hD1, by rw [eD]; exact hD2, by rw [hFe]; exact hF1,
      by rw [hFe]; exact hF2, fun i => ?_, ?_, ?_⟩
    · by_cases hij : i = j
      · subst hij; rw [ecol, hcolS]; exact Or.inl rfl
      · obtain rfl : i = other j := other_eq_iff.1 hij; rw [compS_other_col]; exact hc _
    · by_cases hij : i = j
      · subst hij; exact hBphj
      · obtain rfl : i = other j := other_eq_iff.1 hij
        refine BPh_transfer (hph _) (compS_other_ph l j τ cf) rfl rfl
          (fun hR => by rw [other_other] at hR; exact absurd hnzj (hcr j hR))
          (fun hall => absurd (hall j) (not_not.2 hnzj))
    · rintro ⟨h0, h1⟩
      rcases fin_two' j with rfl | rfl
      · exact hno (by rw [← hnzo]; exact h1)
      · exact hno (by rw [← hnzo]; exact h0)
    · intro i hi
      by_cases hij : i = j
      · subst hij; rw [ecol, hcolS] at hi; exact absurd hi (by decide)
      · obtain rfl : i = other j := other_eq_iff.1 hij
        rw [compS_other_col] at hi; rw [hnzo]; exact hcr _ hi

theorem uIcc_self_eq {a z : ℝ} (h : z ∈ Set.uIcc a a) : z = a := by
  rw [Set.uIcc_self] at h; exact h

theorem band_move {l : LS} {j : Fin 2} {y : ℝ} (hB : Band l) (hj : l.ph j = .moving y)
    (hy : y ≠ l.pos j) {z : ℝ} (hz : z ∈ Set.uIcc (l.pos j) y) (l' : LS)
    (hDl : Dst l' = Dst l + ori j * (z - l.pos j)) (hFl : Fv l' = Fv l)
    (hph' : l'.ph (other j) = l.ph (other j)) (hpo : l'.pos (other j) = l.pos (other j))
    (hcol : l'.col = l.col) (hhal : l'.hal = l.hal)
    (hj' : BPh l' j) (hpj : l'.ph j = .moving y ∨ l'.ph j = .idle) : Band l' := by
  obtain ⟨hh, hc, hD1, hD2, hF1, hF2, hph, hnn, hcr⟩ := hB
  have hnzj : Nz l j := Or.inl ⟨y, hj, hy⟩
  have hno : ¬ Nz l (other j) := by
    intro h; rcases fin_two' j with rfl | rfl
    · exact hnn ⟨hnzj, h⟩
    · exact hnn ⟨h, hnzj⟩
  have hF := Fv_band hph hno
  have hrj : rp l j = ori j * (y - l.pos j) := by simp [rp, hj, rpOf]
  obtain ⟨h1, -⟩ := ori_mem_uIcc j hz
  rw [← hrj, Set.mem_uIcc] at h1
  have hnzo : Nz l' (other j) ↔ Nz l (other j) := Nz_congr hph' hpo
  have hcj : l.col j = cS := by
    rcases hc j with h | h
    · exact h
    · exact absurd hnzj (hcr j h)
  refine ⟨by rw [hhal]; exact hh, by rw [hcol]; exact hc, ?_, ?_, by rw [hFl]; exact hF1,
    by rw [hFl]; exact hF2, fun i => ?_, ?_, ?_⟩
  · rw [hDl]; rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> linarith
  · rw [hDl]; rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> linarith
  · by_cases hij : i = j
    · subst hij; exact hj'
    · obtain rfl : i = other j := other_eq_iff.1 hij
      rcases hph (other j) with h | ⟨y', h, hy'⟩ | ⟨τ', cf', h, h1' | ⟨-, -, -, h5⟩⟩
      · exact Or.inl (by rw [hph']; exact h)
      · exact Or.inr (Or.inl ⟨y', by rw [hph']; exact h, by rw [hpo]; exact hy'⟩)
      · exact Or.inr (Or.inr ⟨τ', cf', by rw [hph']; exact h, Or.inl h1'⟩)
      · exact absurd hnzj (h5 j)
  · rintro ⟨h0, h1'⟩
    rcases fin_two' j with rfl | rfl
    · exact hno (hnzo.1 h1')
    · exact hno (hnzo.1 h0)
  · intro i hi
    rw [hcol] at hi
    by_cases hij : i = j
    · subst hij; rw [hcj] at hi; exact absurd hi (by decide)
    · obtain rfl : i = other j := other_eq_iff.1 hij
      rw [hnzo]; exact hcr _ hi

theorem band_progress {l : LS} {j : Fin 2} {y z : ℝ} (hB : Band l) (hj : l.ph j = .moving y)
    (hz : z ∈ Set.uIcc (l.pos j) y) : Band (progS l j z) := by
  by_cases hy : y = l.pos j
  · rw [hy] at hz
    have : progS l j z = l := by
      rw [uIcc_self_eq hz]; simp only [progS, update_same_eq]
    rw [this]; exact hB
  obtain ⟨eD, ej, eo⟩ := progress_eff (z := z) hj
  have hrj : rp l j = ori j * (y - l.pos j) := by simp [rp, hj, rpOf]
  have hFe : Fv (progS l j z) = Fv l := by
    rw [Fv_eq _ j, Fv_eq l j, eD, ej, eo, hrj]; ring
  refine band_move hB hj hy hz _ eD hFe rfl (progS_other l j z) rfl rfl ?_ (Or.inl hj)
  refine Or.inr (Or.inl ⟨y, hj, ?_⟩)
  have hyl : |y - l.pos j| ≤ 1 / 2 := by
    rcases hB.2.2.2.2.2.2.1 j with h | ⟨y', h, h'⟩ | ⟨τ, cf, h, -⟩ <;> rw [hj] at h
    · cases h
    · simp only [LPh.moving.injEq] at h; subst h; exact h'
    · cases h
  simp only [progS, Function.update_self]
  rw [Set.mem_uIcc] at hz
  rw [abs_le] at hyl ⊢
  rcases hz with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> constructor <;> linarith [hyl.1, hyl.2]

theorem band_arrive {l : LS} {j : Fin 2} {y : ℝ} (hB : Band l) (hj : l.ph j = .moving y) :
    Band (arrS l j y) := by
  obtain ⟨eD, ej, eo⟩ := arrive_eff hj
  have hrj : rp l j = ori j * (y - l.pos j) := by simp [rp, hj, rpOf]
  have hFe : Fv (arrS l j y) = Fv l := by
    rw [Fv_eq _ j, Fv_eq l j, eD, ej, eo, hrj]; ring
  have hidle : BPh (arrS l j y) j := Or.inl (by simp [arrS])
  by_cases hy : y = l.pos j
  · subst hy
    obtain ⟨hh, hc, hD1, hD2, hF1, hF2, hph, hnn, hcr⟩ := hB
    have hpos : (arrS l j (l.pos j)).pos = l.pos := by simp [arrS, update_same_eq]
    have hnzj : ¬ Nz (arrS l j (l.pos j)) j := by
      rintro (⟨y, h, -⟩ | ⟨τ, cf, h, -⟩) <;> simp [arrS] at h
    have hnzo : Nz (arrS l j (l.pos j)) (other j) ↔ Nz l (other j) :=
      Nz_congr (arrS_other_ph l j _) (arrS_other_pos l j _)
    have hDe : Dst (arrS l j (l.pos j)) = Dst l := by simp [Dst, hpos]
    refine ⟨hh, hc, by rw [hDe]; exact hD1, by rw [hDe]; exact hD2, by rw [hFe]; exact hF1,
      by rw [hFe]; exact hF2, fun i => ?_, ?_, ?_⟩
    · by_cases hij : i = j
      · subst hij; exact hidle
      · obtain rfl : i = other j := other_eq_iff.1 hij
        refine BPh_transfer (hph _) (arrS_other_ph l j _) (arrS_other_pos l j _)
          (by rw [other_other, hpos]) (fun h => h) (fun hall k => ?_)
        by_cases hk : k = j
        · subst hk; exact hnzj
        · obtain rfl : k = other j := other_eq_iff.1 hk
          rw [hnzo]; exact hall _
    · rintro ⟨h0, h1⟩
      rcases fin_two' j with rfl | rfl
      · exact hnzj h0
      · exact hnzj h1
    · intro i hi
      by_cases hij : i = j
      · subst hij; exact hnzj
      · obtain rfl : i = other j := other_eq_iff.1 hij
        rw [hnzo]; exact hcr _ hi
  · exact band_move hB hj hy (Set.right_mem_uIcc) _ eD hFe (arrS_other_ph l j y)
      (arrS_other_pos l j y) rfl rfl hidle (Or.inr (by simp [arrS]))

/-! ### The combined steps -/

/-- The first `Come`: a *Compute* on a snapshot of `Ready`. -/
def BandExit (l : LS) (ev : Ev 2 P) : Prop :=
  ∃ j τ cf, ev = .compute j ∧ ¬ l.hal j ∧ l.ph j = .looked τ cf ∧ (cf (other j)).2 = cR

section Combined

variable {u₀ e : P} (he : ‖e‖ = 1)
include he

theorem band_step {l : LS} {adv : PlaneAdv 2} {ev : Ev 2 P} (hI : LInv l) (hB : Band l) :
    Band (lstep u₀ e l adv ev) ∨ BandExit l ev := by
  rcases lstep_cases' he l adv ev with h | ⟨j, rfl, hn, hj, h⟩ | ⟨j, τ, cf, rfl, hn, hj, h⟩ |
    ⟨j, y, z, hn, hj, hz, h⟩ | ⟨j, y, rfl, hn, hj, h⟩ <;> rw [h]
  · exact Or.inl hB
  · exact Or.inl (band_look _ hB hj)
  · rcases col_cases (cf (other j)).2 with hS | hR | hC
    · exact Or.inl (band_compute_S hI hB hj hS)
    · exact Or.inr ⟨j, τ, cf, rfl, hn, hj, hR⟩
    · exfalso
      rcases hB.2.2.2.2.2.2.1 j with h' | ⟨y, h', -⟩ | ⟨τ', cf', h', ⟨hS, -⟩ | ⟨hR, -⟩⟩ <;>
        rw [hj] at h'
      · cases h'
      · cases h'
      · simp only [LPh.looked.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; rw [hC] at hS
        exact absurd hS (by decide)
      · simp only [LPh.looked.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; rw [hC] at hR
        exact absurd hR (by decide)
  · exact Or.inl (band_progress hB hj hz)
  · exact Or.inl (band_arrive hB hj)

theorem pin_step {l : LS} {adv : PlaneAdv 2} {ev : Ev 2 P} (hI : LInv l) (hP : PIn l) :
    (PIn (lstep u₀ e l adv ev) ∧ Fv (lstep u₀ e l adv ev) ≤ Fv l) ∨ Band (lstep u₀ e l adv ev) := by
  rcases lstep_cases' he l adv ev with h | ⟨j, rfl, hn, hj, h⟩ | ⟨j, τ, cf, rfl, hn, hj, h⟩ |
    ⟨j, y, z, hn, hj, hz, h⟩ | ⟨j, y, rfl, hn, hj, h⟩ <;> rw [h]
  · exact Or.inl ⟨hP, le_rfl⟩
  · rcases pin_look (adv.travel j) hP hj with ⟨h1, h2⟩ | h1
    · exact Or.inl ⟨h1, by rw [h2]; linarith⟩
    · exact Or.inr h1
  · obtain ⟨h1, h2⟩ := pin_compute hI hP hj; exact Or.inl ⟨h1, h2.le⟩
  · obtain ⟨h1, h2⟩ := pin_progress hP hj hz; exact Or.inl ⟨h1, h2.le⟩
  · obtain ⟨h1, h2⟩ := pin_arrive hP hj; exact Or.inl ⟨h1, h2.le⟩

theorem paw_step {l : LS} {adv : PlaneAdv 2} {ev : Ev 2 P} (hI : LInv l) (hP : PAway l) :
    (PAway (lstep u₀ e l adv ev) ∧ Fv l ≤ Fv (lstep u₀ e l adv ev)) ∨ Band (lstep u₀ e l adv ev) := by
  rcases lstep_cases' he l adv ev with h | ⟨j, rfl, hn, hj, h⟩ | ⟨j, τ, cf, rfl, hn, hj, h⟩ |
    ⟨j, y, z, hn, hj, hz, h⟩ | ⟨j, y, rfl, hn, hj, h⟩ <;> rw [h]
  · exact Or.inl ⟨hP, le_rfl⟩
  · rcases paw_look (adv.travel j) hP hj with ⟨h1, h2⟩ | h1
    · exact Or.inl ⟨h1, by rw [h2]; linarith⟩
    · exact Or.inr h1
  · obtain ⟨h1, h2⟩ := paw_compute hI hP hj; exact Or.inl ⟨h1, h2.ge⟩
  · obtain ⟨h1, h2⟩ := paw_progress hP hj hz; exact Or.inl ⟨h1, h2.ge⟩
  · obtain ⟨h1, h2⟩ := paw_arrive hP hj; exact Or.inl ⟨h1, h2.ge⟩

end Combined

end MobilityMatters.Survey.Gathering.FcomAlg5
