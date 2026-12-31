module

public import MobilityMatters.Survey.Gathering.NakaiLineLive2

@[expose] public section

/-!
# Nakai et al., three robots: the three-point stages end (C3b, A0)

`proof/gathering-lights-async.md` §8, step 3.  In a fair run, the all-E stage `C3b` cannot last
forever (the inner robot reaches the midpoint, cycle by cycle at least `δ = 1` closer; then the end
robots turn S), nor can a start on three points `A0` (the inner robot reaches its nearest end).
-/

namespace MobilityMatters.Survey.Gathering.Nakai

open Classical

set_option linter.unusedSectionVars false

/-- **Descent**: a positive real potential cannot drop by `1` forever. -/
theorem descent (D : ℕ → ℝ) (Good : ℕ → Prop) (hpos : ∀ t, Good t → 0 < D t)
    (hstep : ∀ t, Good t → ∃ t', Good t' ∧ D t' + 1 ≤ D t) (t₀ : ℕ) (h0 : Good t₀) : False := by
  have key : ∀ n : ℕ, ∀ t, Good t → D t ≤ n → False := by
    intro n
    induction n with
    | zero => intro t ht hD; have := hpos t ht; push_cast at hD; linarith
    | succ n ih =>
      intro t ht hD
      obtain ⟨t', ht', hD'⟩ := hstep t ht
      exact ih t' ht' (by push_cast at hD; linarith)
  exact key ⌈D t₀⌉₊ t₀ h0 (Nat.le_ceil _)

/-- A point `y` between `x` and `m` (in either order) is at most as far from `m` as `x` is. Used in
`C3b_ends`: the inner robot never gets farther from the midpoint. -/
theorem abs_toward {x m y : ℝ} (hy : y ∈ Set.uIcc x m) : |y - m| ≤ |x - m| := by
  rw [Set.mem_uIcc] at hy
  rcases hy with ⟨a, b⟩ | ⟨a, b⟩
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

/-- If `y` is between `x` and `m` (in either order) and at distance at least `1` from `x`, then `y` is
closer to `m` than `x` by at least `1`. Used in `C3b_ends` and `A0_ends` for the drop by `1` that
`descent` needs. -/
theorem abs_toward_one {x m y : ℝ} (hy : y ∈ Set.uIcc x m) (h1 : 1 ≤ |y - x|) : |y - m| + 1 ≤ |x - m| := by
  rw [Set.mem_uIcc] at hy
  rcases hy with ⟨a, b⟩ | ⟨a, b⟩
  · rw [abs_of_nonneg (by linarith)] at h1
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith)] at h1
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

variable {s : ℕ → S1} (hR : IsRun1 s)
include hR

/-! ## The all-E stage -/

/-- **The all-E stage ends.** -/
theorem C3b_ends {L R : ℝ} {T : ℕ} (hI : ∀ t ≥ T, InvC3b L R (s t)) : False := by
  set m := (L + R) / 2 with hm
  obtain ⟨j, hj1, hj2, hk, hkk, -, -, -⟩ := (hI T le_rfl).roles
  have hLR := (hI T le_rfl).lt
  obtain ⟨a, c, haj, hcj, hac, hxa, hxc, hall⟩ := ends_pair hLR.ne hk hkk
  -- the roles at every time: `j` inside, the others where they were
  have fix : ∀ t ≥ T, ∀ k, k ≠ j → (s t).x k = (s T).x k := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro k _; rfl
    | succ t ht ih =>
      intro k hkj
      obtain ⟨j', hj'1, hj'2, -, -, -, -, hoth⟩ := (hI t ht).roles
      have hjj : j' = j := by
        by_contra hne
        rw [ih j' hne] at hj'1 hj'2
        rcases hk j' hne with e | e <;> rw [e] at hj'1 hj'2 <;> linarith
      subst hjj
      rw [x_step_stat (hR.step t) (hoth k hkj).1, ih k hkj]
  have roles : ∀ t ≥ T, L < (s t).x j ∧ (s t).x j < R ∧
      MvIn (s t) j (fun y => y ∈ Set.uIcc ((s t).x j) m) ∧
      PendIs (s t) j (fun w d => w = cE ∧ (d = (s t).x j ∨ d = m)) := by
    intro t ht
    obtain ⟨j', hj'1, hj'2, -, -, hmv, hpd, -⟩ := (hI t ht).roles
    have hjj : j' = j := by
      by_contra hne
      rw [fix t ht j' hne] at hj'1 hj'2
      rcases hk j' hne with e | e <;> rw [e] at hj'1 hj'2 <;> linarith
    subst hjj; exact ⟨hj'1, hj'2, hmv, hpd⟩
  have hxa' : ∀ t ≥ T, (s t).x a = L := fun t ht => by rw [fix t ht a haj]; exact hxa
  have hxc' : ∀ t ≥ T, (s t).x c = R := fun t ht => by rw [fix t ht c hcj]; exact hxc
  -- the distance of `j` to the midpoint never grows
  have mono : ∀ t ≥ T, |(s (t + 1)).x j - m| ≤ |(s t).x j - m| := by
    intro t ht
    cases h : (s t).ph j with
    | idle => rcases step_idle (hR.step t) h with ⟨-, e, -⟩ | ⟨-, -, e, -⟩ <;> rw [e]
    | pend w d => rcases step_pend (hR.step t) h with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> rw [e]
    | mv y =>
      have hy := (roles t ht).2.2.1 y h
      rcases step_mv (hR.step t) h with ⟨-, -, e⟩ | ⟨-, -, e⟩
      · exact abs_toward (Set.uIcc_subset_uIcc Set.left_mem_uIcc hy e)
      · rw [e]; exact abs_toward hy
  have mono' : ∀ t ≥ T, ∀ u ≥ t, |(s u).x j - m| ≤ |(s t).x j - m| := by
    intro t ht u hu
    induction u, hu using Nat.le_induction with
    | base => exact le_refl _
    | succ u hu ih => exact (mono u (by omega)).trans ih
  -- the inner robot reaches the midpoint
  have reach : ∃ t ≥ T, (s t).x j = m := by
    by_contra hno
    push_neg at hno
    obtain ⟨t₀, ht₀, hidle⟩ := to_idle hR j T
    refine descent (fun t => |(s t).x j - m|) (fun t => t ≥ T ∧ (s t).ph j = .idle)
      (fun t ht => abs_pos.2 (sub_ne_zero.2 (hno t ht.1))) (fun t ht => ?_) t₀ ⟨ht₀, hidle⟩
    obtain ⟨l, c', a', b, y, hl, hlc, hca, hxcy, -, -, hcut, -, ha1, -, ha3⟩ := cycle_from_idle hR t ht.2
    have hxl := (hxcy l hl (by omega)).1
    have hc := hI l (by omega)
    have hout := eval_C3b_inner (cf := cur1 (s l)) haj hac (Ne.symm hcj) hc.allE (hxa' l (by omega))
      (hxc' l (by omega)) (roles l (by omega)).1 (roles l (by omega)).2.1 (hno l (by omega)) b
    rw [hout] at hcut
    simp only at hcut
    refine ⟨a' + 1, ⟨by omega, ha1⟩, ?_⟩
    simp only [ha3]
    rcases hcut.2 with e | e
    · exact absurd (by rw [ha3, e]) (hno (a' + 1) (by omega))
    · exact abs_toward_one hcut.1 e
  obtain ⟨t₁, ht₁, hm₁⟩ := reach
  -- then the end robot `a` turns S
  obtain ⟨t₂, ht₂, hidle⟩ := to_idle hR a t₁
  obtain ⟨l, a', b, hl, hla, -, -, hca⟩ := cycle_colour hR t₂ hidle
  have hjm : (s l).x j = m := by
    have := mono' t₁ ht₁ l (by omega); rw [hm₁, sub_self, abs_zero] at this
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  have hc := hI l (by omega)
  have hout := eval_C3b_mid (cf := cur1 (s l)) haj hac (Ne.symm hcj) hc.allE (hxa' l (by omega))
    (hxc' l (by omega)) (roles l (by omega)).1 (roles l (by omega)).2.1 hjm a haj b
  have := (hI (a' + 1) (by omega)).allE a
  rw [hca, hout] at this; exact absurd this cS_ne_cE'

/-! ## A start on three points -/

/-- **A start on three points ends.** -/
theorem A0_ends {P Q : ℝ} {T : ℕ} (hI : ∀ t ≥ T, InvA0 P Q (s t)) : False := by
  obtain ⟨j, hj1, hj2, hk, hkk, -, -, -⟩ := (hI T le_rfl).roles
  have hPQ := (hI T le_rfl).lt
  obtain ⟨a, c, haj, hcj, hac, hxa, hxc, hall⟩ := ends_pair hPQ.ne hk hkk
  have fix : ∀ t ≥ T, ∀ k, k ≠ j → (s t).x k = (s T).x k := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro k _; rfl
    | succ t ht ih =>
      intro k hkj
      obtain ⟨j', hj'1, hj'2, -, -, -, -, hoth⟩ := (hI t ht).roles
      have hjj : j' = j := by
        by_contra hne
        rw [ih j' hne] at hj'1 hj'2
        rcases hk j' hne with e | e <;> rw [e] at hj'1 hj'2 <;> linarith
      subst hjj
      rw [x_step_stat (hR.step t) (hoth k hkj).1, ih k hkj]
  have inside : ∀ t ≥ T, P < (s t).x j ∧ (s t).x j < Q := by
    intro t ht
    obtain ⟨j', hj'1, hj'2, -⟩ := (hI t ht).roles
    have hjj : j' = j := by
      by_contra hne
      rw [fix t ht j' hne] at hj'1 hj'2
      rcases hk j' hne with e | e <;> rw [e] at hj'1 hj'2 <;> linarith
    subst hjj; exact ⟨hj'1, hj'2⟩
  obtain ⟨t₀, ht₀, hidle⟩ := to_idle hR j T
  refine descent (fun t => min ((s t).x j - P) (Q - (s t).x j)) (fun t => t ≥ T ∧ (s t).ph j = .idle)
    (fun t ht => lt_min (by linarith [(inside t ht.1).1]) (by linarith [(inside t ht.1).2]))
    (fun t ht => ?_) t₀ ⟨ht₀, hidle⟩
  obtain ⟨l, c', a', b, y, hl, hlc, hca, hxcy, -, -, hcut, -, ha1, -, ha3⟩ := cycle_from_idle hR t ht.2
  have hxl := (hxcy l hl (by omega)).1
  obtain ⟨e, hout, he, hn1, hn2⟩ := eval_A0_near (cf := cur1 (s l)) haj hac (Ne.symm hcj)
    (hI l (by omega)).allS (by rw [cur1_fst, fix l (by omega) a haj]; exact hxa)
    (by rw [cur1_fst, fix l (by omega) c hcj]; exact hxc) (inside l (by omega)).1 (inside l (by omega)).2 b
  simp only [cur1_fst] at hn1 hn2
  rw [hout, hxl.symm] at hcut
  rw [hxl] at hn1 hn2
  simp only at hcut
  refine ⟨a' + 1, ⟨by omega, ha1⟩, ?_⟩
  simp only [ha3]
  have hin := inside (a' + 1) (by omega)
  rw [ha3] at hin
  rcases hcut.2 with h1 | h1
  · rcases he with rfl | rfl <;> rw [h1] at hin <;> linarith [hin.1, hin.2]
  · have key := abs_toward_one hcut.1 h1
    rw [hxl] at key
    have hy1 : min (y - P) (Q - y) ≤ |y - e| := by
      rcases he with rfl | rfl
      · rw [abs_of_nonneg (by linarith [hin.1])]; exact min_le_left _ _
      · rw [abs_of_nonpos (by linarith [hin.2])]; rw [neg_sub]; exact min_le_right _ _
    have hx1 : |(s t).x j - e| ≤ min ((s t).x j - P) (Q - (s t).x j) := le_min hn1 hn2
    linarith

end MobilityMatters.Survey.Gathering.Nakai
