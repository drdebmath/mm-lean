module

public import MobilityMatters.Survey.Patrolling.SegmentPartition

@[expose] public section

/-!
# Patrolling the segment: the upper bound of [Haeupler2019Optimal] Theorem 2.1

Any schedule of `k` robots of maximum speeds `v₁, …, v_k` (`V = max vᵢ`) with idle time `I` on the
segment `[0, L]` has `L ≤ I · Σᵢ vᵢ / (1 + vᵢ/V)`.  So the idle time of the generated model's
strategies is at least `L / Σᵢ vᵢ/(1 + vᵢ/V)`: the rows `obligation_lb_Haeupler2019Optimal_segment_1`
and `obligation_optimal_time_segment` (the same proposition).

**The argument** (the right-border argument of the source, simplified).  `Below A t x`: every
robot of `A` stays at `≤ x` during `[t − I, t]`.  If `x < L`, the point `y = min(x + η, L)` is
visited during `[t − I, t]` by some robot `a ∉ A`, at a time `τ`.  The time `t' = τ + s`,
`s = clamp(t − τ, Iv/(v+V), IV/(v+V))` (`v = v_a`), is within `Iv/(v+V)` of `t`, and every
time of `[t' − I, t']` is within `IV/(v+V)` of `τ`; hence `Below (A ∪ {a}) t' (y + I vV/(v+V))`
(this replaces the three cases of the source's Figure 2).  After `k` robots the point `L` is
visited, so `L ≤ x ≤ kη + Σ I vᵢV/(vᵢ+V)`; `η → 0`.
-/

namespace MobilityMatters.Survey.Patrolling.HaeuplerLower

open MobilityMatters.Assemble.Search
open MobilityMatters.Formalization
open MobilityMatters.Search
open MobilityMatters.Survey.Patrolling.SegmentSweep
open Classical

/-! ## 1. The pure statement -/

section pure

variable {k : ℕ} (p : Fin k → ℝ → ℝ) (v : Fin k → ℝ) (V I L : ℝ)

/-- Every robot of `A` stays at `≤ x` during `[t − I, t]`. -/
def Below (A : Finset (Fin k)) (t x : ℝ) : Prop :=
  ∀ i ∈ A, ∀ τ, t - I ≤ τ → τ ≤ t → 0 ≤ τ → p i τ ≤ x

variable {p v V I L}

/-- **[Haeupler2019Optimal] Theorem 2.1**, for positions on a line. -/
theorem patrol_pure (hk : 0 < k) (hv : ∀ i, 0 < v i) (hvV : ∀ i, v i ≤ V) (hI : 0 ≤ I)
    (hL : 0 ≤ L)
    (hlip : ∀ i s t, 0 ≤ s → 0 ≤ t → |p i t - p i s| ≤ v i * |t - s|)
    (hcov : ∀ y, 0 ≤ y → y ≤ L → ∀ s, 0 ≤ s → ∃ i τ, s ≤ τ ∧ τ ≤ s + I ∧ p i τ = y) :
    L ≤ I * ∑ i, v i * V / (v i + V) := by
  have hV : 0 < V := lt_of_lt_of_le (hv ⟨0, hk⟩) (hvV ⟨0, hk⟩)
  set D : Fin k → ℝ := fun i => I * (v i * V / (v i + V)) with hD
  have hD0 : ∀ i, 0 ≤ D i := fun i => by
    have := hv i
    simp only [hD]; positivity
  have hsum : I * ∑ i, v i * V / (v i + V) = ∑ i, D i := by
    rw [Finset.mul_sum]
  rw [hsum]
  apply le_of_forall_pos_le_add
  intro ε hε
  set η := ε / k with hη
  have hη0 : 0 < η := by rw [hη]; exact div_pos hε (by exact_mod_cast hk)
  have hkη : (k : ℝ) * η = ε := by rw [hη]; field_simp
  set K := (k : ℝ) * I + I with hK
  -- the induction
  have claim : ∀ j : ℕ, j ≤ k → ∃ (A : Finset (Fin k)) (t x : ℝ),
      (L ≤ x ∨ A.card = j) ∧ Below p I A t x ∧ 0 ≤ x ∧ x ≤ j * η + ∑ i ∈ A, D i ∧
        K - j * I ≤ t ∧ t ≤ K + j * I := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨∅, K, 0, Or.inr rfl, fun i hi => absurd hi (Finset.notMem_empty i), le_rfl,
        by simp, by simp, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨A, t, x, hcase, hB, hx0, hxb, ht1, ht2⟩ := ih (by omega)
      have hjI : (j : ℝ) * I ≤ (k : ℝ) * I := by
        apply mul_le_mul_of_nonneg_right _ hI; exact_mod_cast (by omega : j ≤ k)
      have htI : I ≤ t := by rw [hK] at ht1; linarith
      have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
      by_cases hLx : L ≤ x
      · refine ⟨A, t, x, Or.inl hLx, hB, hx0, ?_, ?_, ?_⟩
        · rw [hcast]; linarith
        · rw [hcast]; nlinarith
        · rw [hcast]; nlinarith
      · rw [not_le] at hLx
        have hcard : A.card = j := by
          rcases hcase with h | h
          · exact absurd h (not_le.mpr hLx)
          · exact h
        set y := min (x + η) L with hy
        have hyx : x < y := lt_min (by linarith) hLx
        have hyL : y ≤ L := min_le_right _ _
        have hyη : y ≤ x + η := min_le_left _ _
        obtain ⟨a, τ, hτ1, hτ2, hpa⟩ := hcov y (by linarith) hyL (t - I) (by linarith)
        have hτ0 : 0 ≤ τ := by linarith
        have haA : a ∉ A := by
          intro ha
          have := hB a ha τ hτ1 (by linarith) hτ0
          linarith
        -- the clamp
        set va := v a with hva
        have hva0 : 0 < va := hv a
        have hvaV : va ≤ V := hvV a
        set lo := I * va / (va + V) with hlo
        set hi := I * V / (va + V) with hhi
        have hsumV : 0 < va + V := by linarith
        have hlohi : lo + hi = I := by rw [hlo, hhi]; field_simp
        have hlo0 : 0 ≤ lo := by rw [hlo]; positivity
        have hlh : lo ≤ hi := by
          rw [hlo, hhi]; apply div_le_div_of_nonneg_right _ hsumV.le
          exact mul_le_mul_of_nonneg_left hvaV hI
        have hDa : D a = va * hi := by
          simp only [hD]; rw [hhi, ← hva]; field_simp
        have hDa' : D a = V * lo := by
          simp only [hD]; rw [hlo, ← hva]; field_simp
        set e := t - τ with he
        have he0 : 0 ≤ e := by linarith
        have heI : e ≤ I := by linarith
        set s := max lo (min e hi) with hs
        have hs1 : lo ≤ s := le_max_left _ _
        have hs2 : s ≤ hi := max_le hlh (min_le_right _ _)
        have hse : |s - e| ≤ lo := by
          rw [abs_le]
          constructor
          · -- `s ≥ min e hi ≥ e − lo`
            have : min e hi ≤ s := le_max_right _ _
            rcases le_total e hi with h | h
            · rw [min_eq_left h] at this; linarith
            · rw [min_eq_right h] at this; linarith
          · rcases le_total lo (min e hi) with h | h
            · rw [hs, max_eq_right h]; have := min_le_left e hi; linarith
            · rw [hs, max_eq_left h]; linarith
        set t' := τ + s with ht'
        have ht't : |t' - t| ≤ lo := by
          have : t' - t = s - e := by rw [ht', he]; ring
          rw [this]; exact hse
        refine ⟨insert a A, t', y + D a, Or.inr ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem haA, hcard]
        · intro i hi' τ' h1 h2 h0
          rcases Finset.mem_insert.mp hi' with rfl | hiA
          · -- the new robot: within `hi` of `τ`
            have hdist : |τ' - τ| ≤ hi := by
              rw [abs_le]; constructor <;> linarith
            have := hlip i τ τ' hτ0 h0
            rw [hpa] at this
            have h3 : v i * |τ' - τ| ≤ v i * hi := mul_le_mul_of_nonneg_left hdist (hv i).le
            have := (abs_le.mp this).2
            rw [hDa]; linarith
          · -- a robot of `A`: speed `V` from the window of `t`
            have hvi := hvV i
            have hlo' : |t' - t| ≤ lo := ht't
            have hb : p i τ' ≤ x + V * lo := by
              by_cases hin : t - I ≤ τ' ∧ τ' ≤ t
              · have := hB i hiA τ' hin.1 hin.2 h0
                have : 0 ≤ V * lo := mul_nonneg hV.le hlo0
                linarith
              · rcases not_and_or.mp hin with hlt | hgt
                · rw [not_le] at hlt
                  have hb0 := hB i hiA (t - I) le_rfl (by linarith) (by linarith)
                  have hl := hlip i (t - I) τ' (by linarith) h0
                  rw [abs_of_neg (by linarith : τ' - (t - I) < 0)] at hl
                  have hgap : t - I - τ' ≤ lo := by
                    have := (abs_le.mp hlo').1; linarith
                  have : v i * -(τ' - (t - I)) ≤ V * lo := by
                    have := mul_le_mul hvi hgap (by linarith) hV.le
                    linarith
                  have := (abs_le.mp hl).2
                  linarith
                · rw [not_le] at hgt
                  have hb0 := hB i hiA t (by linarith) le_rfl (by linarith)
                  have hl := hlip i t τ' (by linarith) h0
                  rw [abs_of_pos (by linarith : 0 < τ' - t)] at hl
                  have hgap : τ' - t ≤ lo := by
                    have := (abs_le.mp hlo').2; linarith
                  have : v i * (τ' - t) ≤ V * lo := by
                    have := mul_le_mul hvi hgap (by linarith) hV.le
                    linarith
                  have := (abs_le.mp hl).2
                  linarith
            rw [hDa']; linarith
        · linarith [hD0 a]
        · rw [Finset.sum_insert haA, hcast]
          linarith
        · have := (abs_le.mp ht't).1
          have : lo ≤ I := by linarith
          rw [hcast]; linarith
        · have := (abs_le.mp ht't).2
          have : lo ≤ I := by linarith
          rw [hcast]; linarith
  obtain ⟨A, t, x, hcase, hB, -, hxb, ht1, -⟩ := claim k le_rfl
  have htI : I ≤ t := by rw [hK] at ht1; linarith
  have hLx : L ≤ x := by
    rcases hcase with h | h
    · exact h
    · have hA : A = Finset.univ := Finset.eq_univ_of_card A (by rw [h, Fintype.card_fin])
      obtain ⟨i, τ, h1, h2, hpi⟩ := hcov L hL le_rfl (t - I) (by linarith)
      have := hB i (by rw [hA]; exact Finset.mem_univ i) τ h1 (by linarith) (by linarith)
      linarith
  have hsub : ∑ i ∈ A, D i ≤ ∑ i, D i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun i _ _ => hD0 i)
  rw [hkη] at hxb
  linarith

end pure

/-! ## 2. The generated model -/

lemma coord_le_dist (p q : EuclideanSpace ℝ (Fin 2)) : |p 0 - q 0| ≤ dist p q := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  apply Real.abs_le_sqrt
  rw [sq_abs, sq_abs]
  nlinarith [sq_nonneg (p 1 - q 1)]

/-- **The idle time of a patrolling strategy of `model_segment` is at least
`L / Σᵢ vᵢ/(1 + vᵢ/V)`** on every instance it solves. -/
theorem idle_ge (A : Models.model_segment.Algo) (w : Models.model_segment.World)
    (hadm : Models.model_segment.admits A w) (hsol : Models.model_segment.Solves A w) :
    w.1.len / (∑ i ∈ Finset.range w.1.k,
      w.1.speeds i / (1 + w.1.speeds i / (⨆ i : Fin w.1.k, w.1.speeds i))) ≤
        A.1.fenceBound w.1.len w.1.k w.1.speeds := by
  have hwk : w.1.k = A.1.k := hadm
  have hS : (∀ (r : Fin A.1.k → ℝ) (i : Fin A.1.k),
        TwoWayMovement w.1.domain (A.1.γ w.1 r i)) ∧
      Idle (A.1.γ w.1 A.1.coins) w.1.fence (A.1.fenceBound w.1.len w.1.k w.1.speeds) := hsol
  have hIdle := hS.2
  have hdom := segment_domain w.2
  have hpos := segment_speeds_pos w.2
  have hL0 : 0 ≤ w.1.len := le_trans hdom.2.2.2.1 hdom.2.2.2.2
  have hfence : w.1.fence = segmentPlane w.1.len := by rw [hdom.2.1, hdom.1]
  rw [hfence] at hIdle
  set I := A.1.fenceBound w.1.len w.1.k w.1.speeds with hIdef
  have hk : 0 < w.1.k := by
    have : 1 ≤ A.1.k := A.2.1
    omega
  -- the robots of the instance's team
  let p : Fin w.1.k → ℝ → ℝ := fun i τ => (A.1.γ w.1 A.1.coins (Fin.cast hwk i) τ) 0
  let v : Fin w.1.k → ℝ := fun i => w.1.speeds i
  set V := ⨆ i : Fin w.1.k, w.1.speeds i with hV
  have hspeed : ∀ j : Fin A.1.k, SpeedBounded (w.1.speeds j.val) (A.1.γ w.1 A.1.coins j) :=
    (A.2.2.2.1 w.1 w.2).2
  have hlip : ∀ i s t, 0 ≤ s → 0 ≤ t → |p i t - p i s| ≤ v i * |t - s| := by
    intro i s t hs ht
    have hsb := hspeed (Fin.cast hwk i)
    have hv : w.1.speeds (Fin.cast hwk i).val = v i := rfl
    rw [hv] at hsb
    rcases le_total s t with hst | hst
    · have h1 := hsb s t hs hst
      have h2 := coord_le_dist (A.1.γ w.1 A.1.coins (Fin.cast hwk i) t)
        (A.1.γ w.1 A.1.coins (Fin.cast hwk i) s)
      rw [dist_comm] at h2
      rw [abs_of_nonneg (by linarith : 0 ≤ t - s)]
      linarith
    · have h1 := hsb t s ht hst
      have h2 := coord_le_dist (A.1.γ w.1 A.1.coins (Fin.cast hwk i) t)
        (A.1.γ w.1 A.1.coins (Fin.cast hwk i) s)
      rw [abs_of_nonpos (by linarith : t - s ≤ 0)]
      linarith
  have hcov : ∀ y, 0 ≤ y → y ≤ w.1.len → ∀ s, 0 ≤ s →
      ∃ i τ, s ≤ τ ∧ τ ≤ s + I ∧ p i τ = y := by
    intro y hy0 hyL s hs
    have hmem : (!₂[y, 0] : EuclideanSpace ℝ (Fin 2)) ∈ segmentPlane w.1.len := by
      simp [segmentPlane, hy0, hyL]
    obtain ⟨j, τ, ⟨h1, h2⟩, hτ⟩ := hIdle _ hmem s hs
    refine ⟨Fin.cast hwk.symm j, τ, h1, h2, ?_⟩
    show (A.1.γ w.1 A.1.coins (Fin.cast hwk (Fin.cast hwk.symm j)) τ) 0 = y
    rw [show Fin.cast hwk (Fin.cast hwk.symm j) = j from Fin.ext rfl, hτ]
    simp
  have hI : 0 ≤ I := by
    obtain ⟨i, τ, h1, h2, -⟩ := hcov 0 le_rfl hL0 0 le_rfl
    linarith
  have hbdd : BddAbove (Set.range fun i : Fin w.1.k => w.1.speeds i) :=
    (Set.finite_range _).bddAbove
  have hvV : ∀ i, v i ≤ V := fun i => le_ciSup hbdd i
  have hv : ∀ i, 0 < v i := fun i => hpos i
  have hVpos : 0 < V := lt_of_lt_of_le (hv ⟨0, hk⟩) (hvV ⟨0, hk⟩)
  have hmain := patrol_pure hk hv hvV hI hL0 hlip hcov
  -- the survey's form of the sum
  have hsum : ∑ i ∈ Finset.range w.1.k, w.1.speeds i / (1 + w.1.speeds i / V) =
      ∑ i : Fin w.1.k, v i * V / (v i + V) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    have := hv i
    show w.1.speeds i / (1 + w.1.speeds i / V) = w.1.speeds i * V / (w.1.speeds i + V)
    field_simp
    ring
  rw [hsum]
  have hSpos : 0 < ∑ i : Fin w.1.k, v i * V / (v i + V) := by
    apply Finset.sum_pos _ ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    intro i _
    have := hv i
    positivity
  rw [div_le_iff₀ hSpos]
  exact hmain

/-- **[Haeupler2019Optimal] Theorem 2.1, the generated row** — PROVED: every strategy that patrols
every segment it admits declares, on each, an idle time of at least `L / Σᵢ vᵢ/(1 + vᵢ/V)`
(attained at the instance itself).  Non-vacuity: the partition strategy
(`SegmentPartition.part_solves`) in the same model. -/
theorem obligation_lb_Haeupler2019Optimal_segment_1 :
    Claims.patrolling.obligation_lb_Haeupler2019Optimal_segment_1 Models.model_segment
      Models.model_segment_assumptions := by
  intro A hsol w0 hadm _ ε hε
  refine ⟨w0, hadm, rfl, ?_⟩
  have hcost : Models.model_segment.cost A w0 = A.1.fenceBound w0.1.len w0.1.k w0.1.speeds :=
    SearchDistribution.expect_const _ _
  rw [hcost]
  have := idle_ge A w0 hadm (hsol w0 hadm)
  change w0.1.len / (∑ i ∈ Finset.range w0.1.k,
      w0.1.speeds i / (1 + w0.1.speeds i / (⨆ i : Fin w0.1.k, w0.1.speeds i))) - ε ≤ _
  linarith

/-- **The lower half of the survey's tightness** (the same proposition) — PROVED. -/
theorem obligation_optimal_time_segment :
    Claims.patrolling.obligation_optimal_time_segment Models.model_segment
      Models.model_segment_assumptions :=
  obligation_lb_Haeupler2019Optimal_segment_1

end MobilityMatters.Survey.Patrolling.HaeuplerLower

#print axioms MobilityMatters.Survey.Patrolling.HaeuplerLower.obligation_lb_Haeupler2019Optimal_segment_1
#print axioms MobilityMatters.Survey.Patrolling.HaeuplerLower.obligation_optimal_time_segment
