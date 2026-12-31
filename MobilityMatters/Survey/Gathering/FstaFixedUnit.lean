module

public import MobilityMatters.Survey.Gathering.TwoFstaLine
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# NS-FSTA-3-color of Masuzawa (rows 49, 50): three internal colours, fixed unit, rigid SSYNC

Source: [Masuzawa2026Disorientation] §6.1, Theorem 8: under VD+FUD (each robot keeps its own
unit of distance; its rotation and reflection may change at every *Look*) and rigid movement, two
FSTA robots rendezvous under SSYNC with the three colours `A`, `B₀`, `B₁` from the designated
colour `A`.  With `κ d = ⌊log₂ d⌋ mod 2` (the robot's measured distance `d`):
* colour `A`: take `B_{κ d}`, move to the other robot;
* colour `B_k`, `κ d = k`: take `A`, move to the midpoint;
* colour `B_k`, `κ d ≠ k`: keep `B_k`, stay;
* `d = 0`: keep the colour, stay.

The proof (`converges`): from `(A, A)` at distance `D > 0`, one active robot reaches the other; two
swap and record their classes; then two active robots meet at the midpoint, and one active robot
`i` halves the distance, after which the other robot `j` stays for ever (`κ (sⱼ D / 2) ≠ κ (sⱼ D)`,
its unit being fixed) and `i` reaches it at its next activation.

Colours: `A = 0`, `B₀ = 1` (class bit `true`), `B₁ = 2`.
-/

namespace MobilityMatters.Survey.Gathering.FstaFixedUnit

open Classical MobilityMatters MobilityMatters.Common MobilityMatters.Plane
  MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.Gathering.Models MobilityMatters.Survey.Gathering.TwoRobotNormalised
  MobilityMatters.Survey.Gathering.TwoRobotMirror MobilityMatters.Survey.Gathering.TwoFstaLine
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.Plane.SplitCheck (partsOf goalOf goalOf_gathering memoryOf
  memoryOf_access)

/-! ## The distance classes -/

/-- The class bit of a measured distance: `⌊log₂ d⌋` is even. -/
noncomputable def kbit (d : ℝ) : Prop := ⌊Real.logb 2 d⌋ % 2 = 0

/-- **Halving a distance flips its class** (Lemma 1 of the source, `b = 2`, `m = 2`). -/
theorem kbit_half {d : ℝ} (hd : 0 < d) : kbit (d / 2) ↔ ¬ kbit d := by
  unfold kbit
  have h : Real.logb 2 (d / 2) = Real.logb 2 d - 1 := by
    rw [Real.logb_div hd.ne' (by norm_num), Real.logb_self_eq_one (by norm_num)]
  rw [h, Int.floor_sub_one]
  omega

/-! ## The rule -/

/-- **NS-FSTA-3-color** as a line rule: new colour and the fraction of the way to the other
robot. -/
noncomputable def ρM (d : ℝ) (a : Fin 3) : Fin 3 × ℝ :=
  if d = 0 then (a, 0)
  else if a = 0 then (if kbit d then 1 else 2, 1)
  else if (a = 1 ↔ kbit d) then (0, 1 / 2)
  else (a, 0)

theorem ρM_zero_dist (a : Fin 3) : ρM 0 a = (a, 0) := by simp [ρM]

theorem ρM_A {d : ℝ} (hd : d ≠ 0) : ρM d 0 = (if kbit d then 1 else 2, 1) := by
  simp [ρM, hd]

theorem ρM_match {d : ℝ} (hd : d ≠ 0) {a : Fin 3} (ha : a ≠ 0) (hm : a = 1 ↔ kbit d) :
    ρM d a = (0, 1 / 2) := by
  simp only [ρM, hd, ha, if_false]
  rw [if_pos hm]

theorem ρM_mismatch {d : ℝ} (hd : d ≠ 0) {a : Fin 3} (ha : a ≠ 0) (hm : ¬ (a = 1 ↔ kbit d)) :
    ρM d a = (a, 0) := by
  simp only [ρM, hd, ha, if_false]
  rw [if_neg hm]

/-! ## One round -/

section Round

variable (sv : Fin 2 → ℝ) (τ : Fin 2 → ℝ) (A : Set (Fin 2)) (c : Fin 2 → P × Fin 3)

/-- One rigid round of the rule with the fixed units `sv`. -/
noncomputable abbrev R : Fin 2 → P × Fin 3 := lineRound .rigid ρM A (fun i => sv i) τ c

theorem R_active {i : Fin 2} (hi : i ∈ A) :
    R sv τ A c i = ((c i).1 + (ρM (sv i * dist (c i).1 (c (oth i)).1) (c i).2).2 •
        ((c (oth i)).1 - (c i).1), (ρM (sv i * dist (c i).1 (c (oth i)).1) (c i).2).1) := by
  simp only [R, lineRound, hi, if_true, moveTo, target]

theorem R_inactive {i : Fin 2} (hi : i ∉ A) : R sv τ A c i = c i := by
  simp only [R, lineRound, hi, if_false]

/-- The robots are at one point. -/
def G (c : Fin 2 → P × Fin 3) : Prop := (c 0).1 = (c 1).1

theorem oth_zero : oth 0 = 1 := rfl
theorem oth_one : oth 1 = 0 := rfl

theorem pos_oth_of_G {c : Fin 2 → P × Fin 3} (h : G c) (i : Fin 2) : (c (oth i)).1 = (c i).1 := by
  fin_cases i
  · exact h.symm
  · exact h

/-- **A gathered configuration does not move.** -/
theorem gathered_step (h : G c) (i : Fin 2) : (R sv τ A c i).1 = (c i).1 := by
  by_cases hi : i ∈ A
  · rw [R_active sv τ A c hi]
    simp [pos_oth_of_G h i]
  · rw [R_inactive sv τ A c hi]

theorem gathered_step' (h : G c) : G (R sv τ A c) := by
  unfold G
  rw [gathered_step sv τ A c h 0, gathered_step sv τ A c h 1]
  exact h

/-- The state after the swap: distance `D`, each robot with the colour `B` of its class. -/
def Q2 (D : ℝ) (c : Fin 2 → P × Fin 3) : Prop :=
  dist (c 0).1 (c 1).1 = D ∧ ∀ i, (c i).2 ≠ 0 ∧ ((c i).2 = 1 ↔ kbit (sv i * D))

/-- The state after one robot `i` went to the midpoint: distance `D/2`, `i` with colour `A`,
the other with the colour of its class at `D`. -/
def Q3 (D : ℝ) (i : Fin 2) (c : Fin 2 → P × Fin 3) : Prop :=
  dist (c i).1 (c (oth i)).1 = D / 2 ∧ (c i).2 = 0 ∧ (c (oth i)).2 ≠ 0 ∧
    ((c (oth i)).2 = 1 ↔ kbit (sv (oth i) * D))

variable {sv}

theorem dist_oth (c : Fin 2 → P × Fin 3) (i : Fin 2) :
    dist (c i).1 (c (oth i)).1 = dist (c 0).1 (c 1).1 := by
  fin_cases i
  · rfl
  · exact dist_comm _ _

theorem nonempty_cases (hA : A.Nonempty) :
    (0 ∈ A ∧ 1 ∈ A) ∨ (0 ∈ A ∧ 1 ∉ A) ∨ (0 ∉ A ∧ 1 ∈ A) := by
  obtain ⟨k, hk⟩ := hA
  by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases h1 : (1 : Fin 2) ∈ A
  · exact Or.inl ⟨h0, h1⟩
  · exact Or.inr (Or.inl ⟨h0, h1⟩)
  · exact Or.inr (Or.inr ⟨h0, h1⟩)
  · exfalso; fin_cases k <;> simp_all

theorem half_point (x y : P) : x + (1 / 2 : ℝ) • (y - x) = y + (1 / 2 : ℝ) • (x - y) := by
  module

theorem dist_half (x y : P) : dist (x + (1 / 2 : ℝ) • (y - x)) y = dist x y / 2 := by
  rw [dist_eq_norm, dist_eq_norm,
    show x + (1 / 2 : ℝ) • (y - x) - y = (1 / 2 : ℝ) • (x - y) by module, norm_smul]
  norm_num
  ring

/-- **From `(A, A)`**: one active robot reaches the other; two swap and record their classes. -/
theorem AA_step (hsv : ∀ i, 0 < sv i) (hA : A.Nonempty) (h0 : (c 0).2 = 0) (h1 : (c 1).2 = 0)
    (hD : 0 < dist (c 0).1 (c 1).1) :
    G (R sv τ A c) ∨ Q2 sv (dist (c 0).1 (c 1).1) (R sv τ A c) := by
  set D := dist (c 0).1 (c 1).1 with hDdef
  have hm : ∀ i, sv i * dist (c i).1 (c (oth i)).1 ≠ 0 := fun i => by
    rw [dist_oth]; exact (mul_pos (hsv i) hD).ne'
  have hc : ∀ i, (c i).2 = 0 := fun i => by fin_cases i; exacts [h0, h1]
  have act : ∀ i ∈ A, R sv τ A c i = ((c (oth i)).1,
      if kbit (sv i * D) then 1 else 2) := by
    intro i hi
    rw [R_active sv τ A c hi, hc i, ρM_A (hm i), dist_oth]
    refine Prod.ext ?_ rfl
    simp
  rcases nonempty_cases A hA with ⟨a0, a1⟩ | ⟨a0, a1⟩ | ⟨a0, a1⟩
  · right
    refine ⟨?_, fun i => ?_⟩
    · rw [act 0 a0, act 1 a1]; exact dist_comm _ _
    · rw [act i (by fin_cases i; exacts [a0, a1])]
      dsimp only
      split_ifs with hk <;> simp [hk]
  · left
    show (R sv τ A c 0).1 = (R sv τ A c 1).1
    rw [act 0 a0, R_inactive sv τ A c a1]; rfl
  · left
    show (R sv τ A c 0).1 = (R sv τ A c 1).1
    rw [act 1 a1, R_inactive sv τ A c a0]; rfl

/-- **From the swapped state**: two active robots meet at the midpoint; one active robot `i`
goes to the midpoint and takes `A`. -/
theorem Q2_step (hsv : ∀ i, 0 < sv i) (hA : A.Nonempty) {D : ℝ} (hD : 0 < D)
    (h : Q2 sv D c) : G (R sv τ A c) ∨ ∃ i, Q3 sv D i (R sv τ A c) := by
  obtain ⟨hd, hcol⟩ := h
  have act : ∀ i ∈ A, R sv τ A c i = ((c i).1 + (1 / 2 : ℝ) • ((c (oth i)).1 - (c i).1), 0) := by
    intro i hi
    have hm : sv i * dist (c i).1 (c (oth i)).1 ≠ 0 := by
      rw [dist_oth, hd]; exact (mul_pos (hsv i) hD).ne'
    rw [R_active sv τ A c hi, ρM_match hm (hcol i).1 (by rw [dist_oth, hd]; exact (hcol i).2)]
  rcases nonempty_cases A hA with ⟨a0, a1⟩ | ⟨a0, a1⟩ | ⟨a0, a1⟩
  · left
    show (R sv τ A c 0).1 = (R sv τ A c 1).1
    rw [act 0 a0, act 1 a1]
    exact half_point _ _
  · right
    refine ⟨0, ?_, ?_, ?_, ?_⟩
    · show dist (R sv τ A c 0).1 (R sv τ A c 1).1 = D / 2
      rw [act 0 a0, R_inactive sv τ A c a1]
      show dist ((c 0).1 + (1 / 2 : ℝ) • ((c 1).1 - (c 0).1)) (c 1).1 = D / 2
      rw [dist_half, hd]
    · rw [act 0 a0]
    · show (R sv τ A c 1).2 ≠ 0
      rw [R_inactive sv τ A c a1]; exact (hcol 1).1
    · show (R sv τ A c 1).2 = 1 ↔ kbit (sv 1 * D)
      rw [R_inactive sv τ A c a1]; exact (hcol 1).2
  · right
    refine ⟨1, ?_, ?_, ?_, ?_⟩
    · show dist (R sv τ A c 1).1 (R sv τ A c 0).1 = D / 2
      rw [act 1 a1, R_inactive sv τ A c a0]
      show dist ((c 1).1 + (1 / 2 : ℝ) • ((c 0).1 - (c 1).1)) (c 0).1 = D / 2
      rw [dist_half, dist_comm, hd]
    · rw [act 1 a1]
    · show (R sv τ A c 0).2 ≠ 0
      rw [R_inactive sv τ A c a0]; exact (hcol 0).1
    · show (R sv τ A c 0).2 = 1 ↔ kbit (sv 0 * D)
      rw [R_inactive sv τ A c a0]; exact (hcol 0).2

theorem oth_oth (i : Fin 2) : oth (oth i) = i := by fin_cases i <;> rfl

/-- **After the halving**: the other robot stays; robot `i` reaches it when active. -/
theorem Q3_step (hsv : ∀ i, 0 < sv i) {D : ℝ} (hD : 0 < D) {i : Fin 2} (h : Q3 sv D i c) :
    (i ∈ A → G (R sv τ A c)) ∧ (i ∉ A → R sv τ A c = c) := by
  obtain ⟨hd, hi0, hj0, hjm⟩ := h
  set j := oth i with hj
  have hdj : dist (c j).1 (c (oth j)).1 = D / 2 := by
    rw [hj, oth_oth, dist_comm]; exact hd
  have hRj : R sv τ A c j = c j := by
    by_cases hja : j ∈ A
    · have hm : sv j * dist (c j).1 (c (oth j)).1 ≠ 0 := by
        rw [hdj]; exact (mul_pos (hsv j) (by linarith)).ne'
      have hmis : ¬ ((c j).2 = 1 ↔ kbit (sv j * dist (c j).1 (c (oth j)).1)) := by
        rw [hdj, show sv j * (D / 2) = (sv j * D) / 2 by ring,
          kbit_half (mul_pos (hsv j) hD)]
        rw [hjm]; tauto
      rw [R_active sv τ A c hja, ρM_mismatch hm hj0 hmis]
      simp
    · exact R_inactive sv τ A c hja
  refine ⟨fun hia => ?_, fun hia => ?_⟩
  · have hm : sv i * dist (c i).1 (c (oth i)).1 ≠ 0 := by
      rw [hd]; exact (mul_pos (hsv i) (by linarith)).ne'
    have hRi : (R sv τ A c i).1 = (c j).1 := by
      rw [R_active sv τ A c hia, hi0, ρM_A hm]
      simp only [one_smul, add_sub_cancel]
      rfl
    have hGi : (R sv τ A c i).1 = (R sv τ A c (oth i)).1 := by
      rw [hRi, ← hj, hRj]
    fin_cases i
    · exact hGi
    · exact hGi.symm
  · funext k
    by_cases hk : k = i
    · subst hk; exact R_inactive sv τ A c hia
    · have : k = j := by
        rw [hj]; fin_cases i <;> fin_cases k <;> simp_all <;> rfl
      rw [this, hRj]

end Round

/-! ## Convergence -/

/-- **Theorem 8 of [Masuzawa2026Disorientation]**, analytic form: every rigid SSYNC run of
NS-FSTA-3-color from `(A, A)`, with fixed units, gathers. -/
theorem converges : LineConverges .rigid .fixed ρM 0 := by
  intro cf σ s τ h0 hnon hfair hu hpos hstep
  obtain ⟨sv, hsv⟩ := hu
  have hsvp : ∀ i, 0 < sv i := fun i => by rw [← hsv 0 i]; exact hpos 0 i
  have hst : ∀ t, cf (t + 1) = R sv (τ t) (σ t) (cf t) := fun t => by
    rw [hstep t, show s t = fun i => sv i from funext (hsv t)]
  -- once gathered, the positions are constant
  have hforever : ∀ T, G (cf T) → ∀ n, G (cf (T + n)) ∧ ∀ i, (cf (T + n) i).1 = (cf T i).1 := by
    intro T hG n
    induction n with
    | zero => exact ⟨hG, fun _ => rfl⟩
    | succ n ih =>
      rw [← Nat.add_assoc, hst]
      exact ⟨gathered_step' sv _ _ _ ih.1,
        fun i => (gathered_step sv _ _ _ ih.1 i).trans (ih.2 i)⟩
  have hev : ∃ T, G (cf T) := by
    by_cases hD : dist (cf 0 0).1 (cf 0 1).1 = 0
    · exact ⟨0, dist_eq_zero.1 hD⟩
    have hDp : 0 < dist (cf 0 0).1 (cf 0 1).1 := lt_of_le_of_ne dist_nonneg (Ne.symm hD)
    set D := dist (cf 0 0).1 (cf 0 1).1 with hDdef
    rcases AA_step (τ 0) (σ 0) (cf 0) hsvp (hnon 0) (h0 0) (h0 1) hDp with hG | hQ2
    · exact ⟨1, by rw [hst 0]; exact hG⟩
    rw [← hst 0] at hQ2
    rcases Q2_step (τ 1) (σ 1) (cf 1) hsvp (hnon 1) hDp hQ2 with hG | ⟨i, hQ3⟩
    · exact ⟨2, by rw [hst 1]; exact hG⟩
    rw [← hst 1] at hQ3
    have hstay : ∀ n, (∃ T, G (cf T)) ∨ cf (2 + n) = cf 2 := by
      intro n
      induction n with
      | zero => exact Or.inr rfl
      | succ n ih =>
        rcases ih with h | heq
        · exact Or.inl h
        have hQ : Q3 sv D i (cf (2 + n)) := by rw [heq]; exact hQ3
        have key := Q3_step (τ (2 + n)) (σ (2 + n)) (cf (2 + n)) hsvp hDp hQ
        by_cases hi : i ∈ σ (2 + n)
        · exact Or.inl ⟨2 + n + 1, by rw [hst]; exact key.1 hi⟩
        · right
          rw [← Nat.add_assoc, hst, key.2 hi, heq]
    obtain ⟨t', ht', hi⟩ := hfair i 2
    rcases hstay (t' - 2) with h | heq
    · exact h
    · have heq' : cf t' = cf 2 := by
        rw [show t' = 2 + (t' - 2) by omega]; exact heq
      have hQ : Q3 sv D i (cf t') := by rw [heq']; exact hQ3
      exact ⟨t' + 1, by rw [hst]; exact (Q3_step _ _ _ hsvp hDp hQ).1 hi⟩
  obtain ⟨T, hG⟩ := hev
  refine ⟨T, (cf T 0).1, fun t ht i => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
  have := (hforever T hG n).2 i
  show (cf (T + n) i).1 = (cf T 0).1
  rw [this]
  fin_cases i
  · rfl
  · exact hG.symm

/-! ## The rows -/

/-- **Row `obligation_Masuzawa2026Disorientation_two_fsta_rigid_1`**: three colours suffice
(Theorem 8 of [Masuzawa2026Disorientation]), in the generated model (`fixed` unit, rigid,
SSYNC). -/
theorem obligation_Masuzawa2026Disorientation_two_fsta_rigid_1_discharged :
    Claims.gathering.obligation_Masuzawa2026Disorientation_two_fsta_rigid_1 model_two_fsta_rigid
      model_two_fsta_rigid_assumptions :=
  claimT_of_line goal_two_fsta_rigid rfl rfl converges (le_refl 3)

/-- **Row `obligation_Flocchini2016Constant_two_fsta_rigid_0`**: at most six colours, met with
the three colours of NS-FSTA-3-color (the six-state Algorithm 1 of [Flocchini2016Constant]
needs fixed directions, which the generated model does not give). -/
theorem obligation_Flocchini2016Constant_two_fsta_rigid_0_discharged :
    Claims.gathering.obligation_Flocchini2016Constant_two_fsta_rigid_0 model_two_fsta_rigid
      model_two_fsta_rigid_assumptions :=
  claimT_of_line goal_two_fsta_rigid rfl rfl converges (by norm_num)

/-- **Row `obligation_optimal_colours_two_fsta_rigid`**: the colour complexity is exactly three
(row 50 above, and Theorem 1 of [Otaka2026TwoState] in the model with a fixed unit, row 51:
`TwoRobotMirror.obligation_lb_Otaka2026TwoState_two_fsta_rigid_0_discharged`). -/
theorem obligation_optimal_colours_two_fsta_rigid_discharged :
    Claims.gathering.obligation_optimal_colours_two_fsta_rigid model_two_fsta_rigid
      model_two_fsta_rigid_assumptions :=
  TeamClass.colourComplexityIsT_of_claim_question (q := 2)
    obligation_Masuzawa2026Disorientation_two_fsta_rigid_1_discharged
    obligation_lb_Otaka2026TwoState_two_fsta_rigid_0_discharged

/-- **The smaller values exist** in a two-robot model with a light and a unit of distance: the
one-colour idle program is admitted on a start of two distinct points. -/
theorem small_admittedU {mem : PlaneMemory} {mv : PlaneMovement} {sch : PlaneScheduler}
    {u : PlaneUnit} (goal : PlaneGoal) (hg : goal.family = .gathering) (ht : goal.team = .two)
    (hm : mem ≠ .oblivious) :
    ∃ (alg : (compose (axesU mem mv sch u) goal (partsOf (axesU mem mv sch u) goal)).Algo)
      (w : (compose (axesU mem mv sch u) goal (partsOf (axesU mem mv sch u) goal)).World),
      (compose (axesU mem mv sch u) goal (partsOf (axesU mem mv sch u) goal)).admits alg w ∧
        (compose (axesU mem mv sch u) goal (partsOf (axesU mem mv sch u) goal)).colours alg = 1 ∧
            Function.Injective w.1.2.start := by
  refine ⟨⟨2, PlaneProgram.ofAlgo (idlePlaneAlgo _ 2),
      (partsOf (axesU mem mv sch u) goal).admitsIdle (axesU mem mv sch u) goal (memoryOf_access _) 2
        (by rw [ht]; rfl)⟩,
    ⟨⟨2, inst2⟩, ⟨by rw [ht]; rfl, trivial, by
      show (goalOf goal).start _ _ _
      rw [goalOf_gathering hg]
      simp [Assumptions.Family.Gathering.Goal.meaning, axesU]⟩⟩, rfl, ?_, inst2_injective⟩
  show (memoryOf mem).colours 1 = 1
  cases mem
  · exact absurd rfl hm
  all_goals rfl

/-- **The lower bound of row 51 is not vacuous**: a uniform program with three colours meets
the goal on every instance (row 50), and a uniform one-colour program covers a start of two
distinct points. -/
theorem two_fsta_rigid_nonvacuousT :
    ClaimT model_two_fsta_rigid .finite (Bound.atMost (fun _ => 3)) .finite .finite ∧
    ∃ (v : model_two_fsta_rigid.Algo) (w : model_two_fsta_rigid.World),
      Covers model_two_fsta_rigid .finite 0 v w ∧ model_two_fsta_rigid.coloursAt v w = 1 ∧
        Function.Injective w.1.2.start := by
  refine ⟨obligation_Masuzawa2026Disorientation_two_fsta_rigid_1_discharged, ?_⟩
  obtain ⟨alg, w, hw, hc, hinj⟩ :=
    small_admittedU (mem := .fsta) (mv := .rigid) (sch := .ssync) (u := .fixed)
      goal_two_fsta_rigid rfl rfl (by decide)
  obtain ⟨v, hv, hcv⟩ := TeamClass.assembleT_coloursAt_of_old _ _ alg w hw
  exact ⟨v, w, hv, hcv.trans hc, hinj⟩

end MobilityMatters.Survey.Gathering.FstaFixedUnit
