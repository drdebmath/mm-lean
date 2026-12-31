module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.Sharma2015Optimal.Program
public import MobilityMatters.Survey.MutualVisibility.Shared.ExtIffOf
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.Step
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.Invariant
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.TargetSafe
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.ViewExt

@[expose] public section

/-!
# hullProg (hub task #1844, piece of #1933): the interior robots spread out

Status: PROVED (hub task #1937) from the proved pieces `Step.step_stmt`, `Invariant.round_inv`,
`ViewExt.view_ext` and `TargetSafe.toward_nonpos`. New program (#1844), no paper attribution and
no row credit (coordinator ruling 28 Nov 2026).

| source | Lean name | status |
|---|---|---|
| after `T0` a robot stays or makes an R3 move (new program, #1844) | `move_cases` | PROVED |
| a mover does not move towards a non-extreme robot | `move_nonpos` | PROVED |
| one round spreads the non-extreme robots | `spread_round` | PROVED |
| after `T0` the robots stay in a fixed ball | `bounded` | PROVED |
| the spread potential is bounded and nondecreasing, so moves eventually agree | `eventually_small` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.Spread

open MobilityMatters MobilityMatters.Plane MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program

/-- Equal extreme sets give the same extreme robots. -/
theorem ext_iff_eq {k : ℕ} {c c0 : Config k} (h : extSet c = extSet c0) (i : Fin k) :
    ExtIn c i ↔ ExtIn c0 i := by
  classical
  exact MobilityMatters.Survey.MutualVisibility.Shared.iff_of_filter_eq _ _ h i

/-- **After `T0` a robot stays, or makes an R3 move** `p + θ (f - p)` towards a target `f`. -/
theorem move_cases {k : ℕ} {inst : PlaneInstance k} (hk : 2 ≤ k)
    (hinj : Function.Injective inst.start)
    (e : MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program.Run k inst)
    (he : RunAdmitted inst e) (T0 : ℕ)
    (hT0 : ∀ t, T0 ≤ t → extSet (pos e t) = extSet (pos e T0) ∧
      ∀ i, (∃ a b n, Bdry (pos e t i) (pts (gview (pos e t) (col e t) i)) a b n) →
        pos e (t + 1) i = pos e t i) (t : ℕ) (ht : T0 ≤ t) (i : Fin k) :
    pos e (t + 1) i = pos e t i ∨ ∃ (f : P) (θ : ℝ),
      Target (pos e t i) (gview (pos e t) (col e t) i) f ∧ 0 < θ ∧ θ ≤ 1 ∧
      pos e (t + 1) i = pos e t i + θ • (f - pos e t i) := by
  have hI := inv_of_stmts Invariant.round_inv Step.step_stmt hk hinj e he t
  have h := (Step.step_stmt k inst hk e he).2 t hI.1 i
  by_cases hs : i ∈ e.sched t
  · obtain ⟨D, θ, hA, hθ0, hθ1, hpos, -⟩ := h.2 hs
    rcases hA with h1 | h1 | h1 | h1
    · left
      rw [hpos, (Prod.mk.inj h1.2).2, sub_self, smul_zero, add_zero]
    · left
      obtain ⟨-, a, b, n, hb, -⟩ := h1
      exact (hT0 t ht).2 i ⟨a, b, n, hb⟩
    · exact Or.inr ⟨D, θ, h1.2.2.1, hθ0, hθ1, hpos⟩
    · left
      rw [hpos, (Prod.mk.inj h1.2.2.2).2, sub_self, smul_zero, add_zero]
  · exact Or.inl (h.1 hs).1

/-- **A mover does not move towards a non-extreme robot** (`TargetSafe.toward_nonpos`). -/
theorem move_nonpos {k : ℕ} {inst : PlaneInstance k} (hk : 2 ≤ k)
    (hinj : Function.Injective inst.start)
    (e : MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program.Run k inst)
    (he : RunAdmitted inst e) (T0 : ℕ)
    (hT0 : ∀ t, T0 ≤ t → extSet (pos e t) = extSet (pos e T0) ∧
      ∀ i, (∃ a b n, Bdry (pos e t i) (pts (gview (pos e t) (col e t) i)) a b n) →
        pos e (t + 1) i = pos e t i) (t : ℕ) (ht : T0 ≤ t) (i j : Fin k) (hji : j ≠ i)
    (hj : ¬ ExtIn (pos e t) j) :
    inner ℝ (pos e t j - pos e t i) (pos e (t + 1) i - pos e t i) ≤ 0 := by
  have hI := inv_of_stmts Invariant.round_inv Step.step_stmt hk hinj e he t
  rcases move_cases hk hinj e he T0 hT0 t ht i with h | ⟨f, θ, hT, hθ0, -, hpos⟩
  · rw [h, sub_self, inner_zero_right]
  · have hv : ¬ IsExt (pos e t j) (pts (gview (pos e t) (col e t) j)) := fun h' =>
      hj ((ViewExt.view_ext k (pos e t) hI.1 (col e t) j).1 h')
    have h1 := TargetSafe.toward_nonpos hI hji hv hT
    rw [hpos, add_sub_cancel_left, real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos hθ0.le h1

/-- **One round spreads the interior robots**: after `T0`, for two robots that are not extreme the
squared distance grows by at least the squared difference of their displacements. -/
theorem spread_round {k : ℕ} {inst : PlaneInstance k} (hk : 2 ≤ k)
    (hinj : Function.Injective inst.start)
    (e : MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program.Run k inst)
    (he : RunAdmitted inst e) (T0 : ℕ)
    (hT0 : ∀ t, T0 ≤ t → extSet (pos e t) = extSet (pos e T0) ∧
      ∀ i, (∃ a b n, Bdry (pos e t i) (pts (gview (pos e t) (col e t) i)) a b n) →
        pos e (t + 1) i = pos e t i) :
    ∀ t, T0 ≤ t → ∀ i j : Fin k, ¬ ExtIn (pos e t) i → ¬ ExtIn (pos e t) j →
      ‖pos e t i - pos e t j‖ ^ 2 +
          ‖(pos e (t + 1) i - pos e t i) - (pos e (t + 1) j - pos e t j)‖ ^ 2 ≤
        ‖pos e (t + 1) i - pos e (t + 1) j‖ ^ 2 := by
  intro t ht i j hi hj
  by_cases hij : i = j
  · subst hij
    simp
  have h1 := move_nonpos hk hinj e he T0 hT0 t ht i j (Ne.symm hij) hj
  have h2 := move_nonpos hk hinj e he T0 hT0 t ht j i hij hi
  have h3 : inner ℝ (pos e t i - pos e t j) (pos e (t + 1) i - pos e t i) =
      - inner ℝ (pos e t j - pos e t i) (pos e (t + 1) i - pos e t i) := by
    rw [← inner_neg_left, neg_sub]
  have e1 : pos e (t + 1) i - pos e (t + 1) j = (pos e t i - pos e t j) +
      ((pos e (t + 1) i - pos e t i) - (pos e (t + 1) j - pos e t j)) := by abel
  rw [e1, norm_add_sq_real, inner_sub_right]
  linarith

/-- **After `T0` the robots stay in a fixed ball**: an R3 move ends between the mover and the
foot of an edge between two seen robots. -/
theorem bounded {k : ℕ} {inst : PlaneInstance k} (hk : 2 ≤ k)
    (hinj : Function.Injective inst.start)
    (e : MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program.Run k inst)
    (he : RunAdmitted inst e) (T0 : ℕ)
    (hT0 : ∀ t, T0 ≤ t → extSet (pos e t) = extSet (pos e T0) ∧
      ∀ i, (∃ a b n, Bdry (pos e t i) (pts (gview (pos e t) (col e t) i)) a b n) →
        pos e (t + 1) i = pos e t i) :
    ∀ m i, ‖pos e (T0 + m) i‖ ≤ ∑ a, ‖pos e T0 a‖ := by
  intro m
  induction m with
  | zero =>
      intro i
      exact Finset.single_le_sum (f := fun a => ‖pos e T0 a‖) (fun a _ => norm_nonneg _)
        (Finset.mem_univ i)
  | succ m ih =>
      intro i
      have hB : ∀ a, pos e (T0 + m) a ∈ Metric.closedBall (0 : P) (∑ a, ‖pos e T0 a‖) :=
        fun a => mem_closedBall_zero_iff.2 (ih a)
      show ‖pos e (T0 + m + 1) i‖ ≤ _
      rcases move_cases hk hinj e he T0 hT0 (T0 + m) (Nat.le_add_right _ _) i with
        h | ⟨f, θ, hT, hθ0, hθ1, hpos⟩
      · rw [h]
        exact ih i
      · obtain ⟨c0, d0, hC, hf, -⟩ := hT
        have hconv := convex_closedBall (0 : P) (∑ a, ‖pos e T0 a‖)
        have hc : c0 ∈ Metric.closedBall (0 : P) (∑ a, ‖pos e T0 a‖) := by
          obtain ⟨a, ha, -⟩ := TargetSafe.of_mem_gview hC.1
          have ha' : pos e (T0 + m) a = c0 := ha
          rw [← ha']
          exact hB a
        have hd : d0 ∈ Metric.closedBall (0 : P) (∑ a, ‖pos e T0 a‖) := by
          obtain ⟨a, ha, -⟩ := TargetSafe.of_mem_gview hC.2.1
          have ha' : pos e (T0 + m) a = d0 := ha
          rw [← ha']
          exact hB a
        have hfm : f ∈ Metric.closedBall (0 : P) (∑ a, ‖pos e T0 a‖) := by
          rw [hf]
          exact hconv.openSegment_subset hc hd hC.2.2.2.1
        rw [← mem_closedBall_zero_iff, hpos]
        exact hconv.add_smul_sub_mem (hB i) hfm ⟨hθ0.le, hθ1⟩

/-- The spread potential: the sum of the squared distances over pairs of robots of `N`. -/
noncomputable def phi {k : ℕ} {inst : PlaneInstance k}
    (e : MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program.Run k inst)
    (N : Finset (Fin k)) (t : ℕ) : ℝ :=
  ∑ a ∈ N, ∑ b ∈ N, ‖pos e t a - pos e t b‖ ^ 2

/-- The growth of a squared distance in round `t`. -/
noncomputable def gap {k : ℕ} {inst : PlaneInstance k}
    (e : MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program.Run k inst)
    (t : ℕ) (a b : Fin k) : ℝ :=
  ‖pos e (t + 1) a - pos e (t + 1) b‖ ^ 2 - ‖pos e t a - pos e t b‖ ^ 2

/-- A term of a double sum of nonnegative terms is at most the sum. -/
theorem double_sum_single {ι : Type*} (N : Finset ι) (g : ι → ι → ℝ)
    (hg : ∀ a ∈ N, ∀ b ∈ N, 0 ≤ g a b) {i j : ι} (hi : i ∈ N) (hj : j ∈ N) :
    g i j ≤ ∑ a ∈ N, ∑ b ∈ N, g a b :=
  (Finset.single_le_sum (f := fun b => g i b) (hg i hi) hj).trans
    (Finset.single_le_sum (f := fun a => ∑ b ∈ N, g a b)
      (fun a ha => Finset.sum_nonneg (hg a ha)) hi)

/-- **Eventually the interior robots move almost alike**: for every `ε > 0` there is a round
`T2 ≥ T0` after which any two robots that are not extreme at `T0` have displacements whose
difference has squared norm below `ε`. -/
theorem eventually_small {k : ℕ} {inst : PlaneInstance k} (hk : 2 ≤ k)
    (hinj : Function.Injective inst.start)
    (e : MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program.Run k inst)
    (he : RunAdmitted inst e) (T0 : ℕ)
    (hT0 : ∀ t, T0 ≤ t → extSet (pos e t) = extSet (pos e T0) ∧
      ∀ i, (∃ a b n, Bdry (pos e t i) (pts (gview (pos e t) (col e t) i)) a b n) →
        pos e (t + 1) i = pos e t i) (ε : ℝ) (hε : 0 < ε) :
    ∃ T2, T0 ≤ T2 ∧ ∀ t, T2 ≤ t → ∀ i j : Fin k, ¬ ExtIn (pos e T0) i → ¬ ExtIn (pos e T0) j →
      ‖(pos e (t + 1) i - pos e t i) - (pos e (t + 1) j - pos e t j)‖ ^ 2 < ε := by
  classical
  obtain ⟨N, hNdef⟩ : ∃ N : Finset (Fin k),
      N = Finset.univ.filter (fun a => ¬ ExtIn (pos e T0) a) := ⟨_, rfl⟩
  have hmemN : ∀ a, ¬ ExtIn (pos e T0) a → a ∈ N := fun a ha => by
    rw [hNdef]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩
  have hNt : ∀ t, T0 ≤ t → ∀ a ∈ N, ¬ ExtIn (pos e t) a := fun t ht a ha h => by
    rw [hNdef] at ha
    exact (Finset.mem_filter.1 ha).2 ((ext_iff_eq (hT0 t ht).1 a).1 h)
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = ∑ a, ‖pos e T0 a‖ := ⟨_, rfl⟩
  have hbd : ∀ t, T0 ≤ t → ∀ i, ‖pos e t i‖ ≤ B := fun t ht i => by
    have h := bounded hk hinj e he T0 hT0 (t - T0) i
    rw [Nat.add_sub_cancel' ht] at h
    rw [hBdef]
    exact h
  have hstep : ∀ t, T0 ≤ t → ∀ a ∈ N, ∀ b ∈ N,
      ‖pos e t a - pos e t b‖ ^ 2 +
          ‖(pos e (t + 1) a - pos e t a) - (pos e (t + 1) b - pos e t b)‖ ^ 2 ≤
        ‖pos e (t + 1) a - pos e (t + 1) b‖ ^ 2 :=
    fun t ht a ha b hb =>
      spread_round hk hinj e he T0 hT0 t ht a b (hNt t ht a ha) (hNt t ht b hb)
  have hg : ∀ t, T0 ≤ t → ∀ a ∈ N, ∀ b ∈ N, 0 ≤ gap e t a b := fun t ht a ha b hb => by
    have h := hstep t ht a ha b hb
    have h0 := sq_nonneg ‖(pos e (t + 1) a - pos e t a) - (pos e (t + 1) b - pos e t b)‖
    unfold gap
    linarith
  have hdiff : ∀ t, phi e N (t + 1) - phi e N t = ∑ a ∈ N, ∑ b ∈ N, gap e t a b := by
    intro t
    unfold phi gap
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
  have hle : ∀ t, T0 ≤ t → phi e N t ≤ phi e N (t + 1) := fun t ht => by
    have h := hdiff t
    have h0 : 0 ≤ ∑ a ∈ N, ∑ b ∈ N, gap e t a b :=
      Finset.sum_nonneg fun a ha => Finset.sum_nonneg (hg t ht a ha)
    linarith
  have hinc : ∀ t, T0 ≤ t → ∀ i ∈ N, ∀ j ∈ N, phi e N t +
      ‖(pos e (t + 1) i - pos e t i) - (pos e (t + 1) j - pos e t j)‖ ^ 2 ≤ phi e N (t + 1) := by
    intro t ht i hi j hj
    have h1 := double_sum_single N (gap e t) (hg t ht) hi hj
    have h2 := hdiff t
    have h3 := hstep t ht i hi j hj
    have h4 : gap e t i j = ‖pos e (t + 1) i - pos e (t + 1) j‖ ^ 2 -
        ‖pos e t i - pos e t j‖ ^ 2 := rfl
    linarith
  have hmono : ∀ t, T0 ≤ t → ∀ s, t ≤ s → phi e N t ≤ phi e N s := by
    intro t ht s hs
    induction s, hs using Nat.le_induction with
    | base => exact le_rfl
    | succ s hs ih => exact ih.trans (hle s (ht.trans hs))
  have hM : ∀ t, T0 ≤ t → phi e N t ≤ ∑ a ∈ N, ∑ b ∈ N, (2 * B) ^ 2 := by
    intro t ht
    unfold phi
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    have h1 := norm_sub_le (pos e t a) (pos e t b)
    have h2 := hbd t ht a
    have h3 := hbd t ht b
    have h4 := norm_nonneg (pos e t a - pos e t b)
    nlinarith
  by_contra hcon
  push Not at hcon
  have hgrow : ∀ n : ℕ, ∃ t, T0 ≤ t ∧ phi e N T0 + n * ε ≤ phi e N t := by
    intro n
    induction n with
    | zero => exact ⟨T0, le_rfl, by simp⟩
    | succ n ih =>
        obtain ⟨t, ht, hφ⟩ := ih
        obtain ⟨s, hs, i, j, hi, hj, hε'⟩ := hcon t ht
        have h1 := hinc s (ht.trans hs) i (hmemN i hi) j (hmemN j hj)
        have h2 := hmono t ht s hs
        refine ⟨s + 1, ht.trans (hs.trans (Nat.le_succ s)), ?_⟩
        push_cast
        linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((∑ a ∈ N, ∑ b ∈ N, (2 * B) ^ 2 - phi e N T0) / ε)
  obtain ⟨t, ht, hφ⟩ := hgrow n
  have h1 := hM t ht
  rw [div_lt_iff₀ hε] at hn
  linarith

end MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.Spread
