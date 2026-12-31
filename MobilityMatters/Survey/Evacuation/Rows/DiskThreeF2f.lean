module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Survey.Evacuation.Lemmas.DiskF2FRuns
public import MobilityMatters.Survey.Evacuation.Lemmas.DiskPriorityTwoLower
public import MobilityMatters.Survey.Evacuation.Models.DiskThreeF2f
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.DiskThreeF2f

@[expose] public section

/-!
# Three face-to-face robots: the lower bound row of `disk_three_f2f`

Hub task 432, over the generated model `Models.model_disk_three_f2f` (audit #223, accepted at
commit `d606be5d`; its rulings are the reading below). Source: [Czyzowicz2014Evacuating]
(papers/Czyzowicz2014Evacuating.pdf), Lemma 1 p. 5-6 and Theorem 5 p. 7.

| Source | Lean name | Status |
|---|---|---|
| [Czyzowicz2014Evacuating] Thm 5, `≥ 4.519` (`RNeeds 4518/1000`) | `obligation_lb_Czyzowicz2014Evacuating_disk_three_f2f_0` | PROVED |

**The proof** is Lemma 1 at `k = 3`, in the finite form of
`EvacuationRows/DiskF2FLower.lean` (the `disk_many_f2f` row): `F(p)` is the first time a robot
is at the exit `p` in the run of `p`.
* Case 1 of Lemma 1 (`F2FRuns.early_antipode`): an exit found at a time `τ ≤ F(p) < 3`,
  `τ = 2.518`, costs its antipode `2` more (light cone of face-to-face news, `Cone.cone_lemma`):
  `T ≥ τ + 2 = 4.518`. This is the paper's `3 + απ/3` with `απ/3 = 1.518`.
* Case 2 (the grid of `M = 100000` points): exits found before `τ` number at most
  `3 (τ - 1 + d)/d`, `d = 2 sin (π/M)` (`F2FRuns.early_count`); so the exits found at time `≥ 3`
  (*late*) cannot all lie in a window of `D = 27500` grid steps (`count_num`), and two late exits
  at angle in `[11π/20, 2π - 11π/20]` give `T ≥ 3 + 2 sin (11π/40) ≥ 3 + 1.518`
  (`F2FRuns.late_late`, `chord_num`). This is the paper's `3 + 2 sin (π - απ/2)` with
  `απ = 1.518·3`, the unexplored arc `2π - απ` replaced by the late window.
Both cases give `4.518`, the survey's `4.519` rounded down, as generated (the paper's root
α ≈ 1.4508 gives 4.5192; the printed α = 1.408 is the misprint the audit #223 ruling records).

**Shared lemmas.** `F2FRuns` and its lemmas `first`, `F`, `F_spec`, `agree`, `late_pair`,
`late_late`, `early_antipode`, `early_count`, and `chord_ge`, `dist_rotate`,
`circlePoint_add_two_pi`, `neg_mem_S1`, `dist_neg_of_mem_S1`, `counting_bound_points` are imported
from the lemma file `Lemmas/DiskF2FRuns.lean` (hub task 674), which `EvacuationRows/DiskF2FLower.lean`
(the `disk_many_f2f` rows) and `EvacuationRows/CentroidTwoLower.lean` also use; before #674 this
file held verbatim copies. Only `main3` (the grid at `k = 3`, `τ = 2.518`) and the numerics are
proved here.

**Declared deviations of audit #223 that the proof relies on.** None binding a lower bound. The
model's face-to-face causality (`CommOk`, engine finding SE-f2f-hop: no relay through a third
robot) admits no more algorithms than the paper's, and the proof uses only the weakest reading
`Cone.F2FCausal` (news travels at unit speed from the discovery), which the paper's model also
satisfies, so the bound is the paper's. The deadline is the absolute time `alg.T` (EF2); the
instances used are the one-exit fault-free instances `oInst p` of the team of three, `p` on the
unit circle. Sanity (audit #223): the bound is below the proved upper bound `3 + 2π/3 ≈ 5.094`.
-/

namespace MobilityMatters.Survey.Evacuation.RowsDiskThreeF2f

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationDisk
open MobilityMatters.Survey.EvacuationDisk.WirelessLower
open MobilityMatters.Survey.EvacuationRows
open MobilityMatters.Survey.Evacuation.LemmasDiskF2FRuns

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "S1" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-! ## Numerics -/

/-- `2 sin (11π/40) ≥ 1.518`. -/
theorem chord_num : (1518 : ℝ) / 1000 ≤ 2 * Real.sin (Real.pi * 27500 / 100000) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  set x : ℝ := Real.pi * 9 / 40 with hx
  have e : Real.sin (Real.pi * 27500 / 100000) = Real.cos x := by
    rw [← Real.cos_pi_div_two_sub]; congr 1; rw [hx]; ring
  have hx0 : (7068 : ℝ) / 10000 ≤ x := by rw [hx]; linarith
  have hx1 : x ≤ (7069 : ℝ) / 10000 := by rw [hx]; linarith
  have hxa : |x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hc := LemmasDiskPriorityTwo.cos_lb hxa
  rw [abs_of_nonneg (by linarith)] at hc
  have p2 : x ^ 2 ≤ ((7069 : ℝ) / 10000) ^ 2 := pow_le_pow_left₀ (by linarith) hx1 2
  have p4 : ((7068 : ℝ) / 10000) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx0 4
  have p6 : x ^ 6 ≤ ((7069 : ℝ) / 10000) ^ 6 := pow_le_pow_left₀ (by linarith) hx1 6
  have p8 : x ^ 8 ≤ ((7069 : ℝ) / 10000) ^ 8 := pow_le_pow_left₀ (by linarith) hx1 8
  rw [e]
  norm_num at p2 p4 p6 p8
  linarith

/-- `(M - D - 3) · 2 sin (π/M) > 3 · 1.518` for `M = 100000`, `D = 27500`. -/
theorem count_num :
    3 * ((1518 : ℝ) / 1000) < (100000 - 27500 - 3) * (2 * Real.sin (Real.pi / 100000)) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  set x : ℝ := Real.pi / 100000 with hx
  have hx0 : (31415 : ℝ) / 1000000000 < x := by rw [hx]; linarith
  have hx1 : x < (31416 : ℝ) / 1000000000 := by rw [hx]; linarith
  have hs := Real.sin_gt_sub_cube (x := x) (by linarith)
  have hx3 : x ^ 3 ≤ x * ((31416 : ℝ) / 1000000000) ^ 2 := by
    have : x ^ 2 ≤ ((31416 : ℝ) / 1000000000) ^ 2 := pow_le_pow_left₀ (by linarith) hx1.le 2
    nlinarith
  nlinarith

/-! ## The grid at `k = 3`

`F2FRuns` and its lemmas are those of `Lemmas/DiskF2FRuns.lean`. -/

section Family

variable {k : ℕ} {run : E → Fin k → ℝ → E} {T : ℝ}

/-- **[Czyzowicz2014Evacuating] Lemma 1 and Theorem 5 at `k = 3`**, with `τ = 2.518`, the grid of
`M = 100000` points and the window `D = 27500` (angle `2πD/M = 11π/20`, chord `2 sin (11π/40) ≥ 1.518`). -/
theorem F2FRuns.main3 (h : F2FRuns k run T) (hk3 : k = 3) : (4518 : ℝ) / 1000 ≤ T := by
  classical
  subst hk3
  have hk : 0 < 3 := by omega
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  set τ : ℝ := 2518 / 1000 with hτ
  have hτ1 : 1 ≤ τ := by rw [hτ]; norm_num
  set F := h.F hk with hFdef
  by_cases hA : ∃ p ∈ S1, τ ≤ F p ∧ F p < 3
  · obtain ⟨p, hp, hτp, hp3⟩ := hA
    have hA2 : F p + 2 ≤ T := h.early_antipode hk hp hp3
    calc (4518 : ℝ) / 1000 = τ + 2 := by rw [hτ]; norm_num
      _ ≤ F p + 2 := by linarith
      _ ≤ T := hA2
  push Not at hA
  have hdich : ∀ p ∈ S1, F p < 3 → F p < τ := by
    intro p hp h3
    by_contra hc
    push Not at hc
    exact absurd (hA p hp hc) (not_le.mpr h3)
  -- the grid
  set M : ℕ := 100000 with hM
  set D : ℕ := 27500 with hD
  have hMR : (M : ℝ) = 100000 := by rw [hM]; norm_num
  have hDR : (D : ℝ) = 27500 := by rw [hD]; norm_num
  have h3D : 3 * D + 1 ≤ M := by rw [hM, hD]; norm_num
  have hM2 : 2 ≤ M := by omega
  have hMpos : (0 : ℝ) < M := by rw [hMR]; norm_num
  set d : ℝ := 2 * Real.sin (Real.pi / M) with hd
  have hdpos : 0 < d := by
    have hM2R : (2 : ℝ) ≤ M := by exact_mod_cast hM2
    have : Real.pi / M < Real.pi := by
      rw [div_lt_iff₀ hMpos]; nlinarith
    have := Real.sin_pos_of_pos_of_lt_pi (div_pos hpi hMpos) this
    linarith
  -- the count of the early points
  have hcount : ∀ n : ℕ, n < D → ∀ P : Finset E, (M : ℝ) - n - 1 ≤ P.card →
      (∀ e ∈ P, e ∈ S1 ∧ F e < τ) → (∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁ ≠ e₂ → d ≤ dist e₁ e₂) →
        False := by
    intro n hn P hcard hP hsep
    have hb := le_trans (mul_le_mul_of_nonneg_right hcard hdpos.le)
      (h.early_count hk hτ1 P hP hdpos hsep)
    have hnR : (n : ℝ) + 1 ≤ 27500 := by
      have : n + 1 ≤ D := hn
      have : ((n + 1 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    have hc := count_num
    rw [hMR] at hb hd
    rw [← hd] at hc
    rw [hτ] at hb
    have hm := mul_le_mul_of_nonneg_right (show (72500 : ℝ) ≤ 100000 - n - 1 by linarith) hdpos.le
    linarith
  by_cases hL : ∃ u ∈ S1, 3 ≤ F u
  swap
  · -- no late exit: every grid point is early
    push Not at hL
    exfalso
    have hinj : Set.InjOn (gridPt M) (Finset.range M) := by
      intro a ha b hb hab
      by_contra hne
      have := gridPt_sep hM2 (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hne
      rw [hab, dist_self] at this
      linarith
    apply hcount 0 (by omega) ((Finset.range M).image (gridPt M))
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range]; push_cast; linarith
    · intro e he
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp he
      exact ⟨gridPt_mem M l, hdich _ (gridPt_mem M l) (hL _ (gridPt_mem M l))⟩
    · intro e₁ he₁ e₂ he₂ hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he₂
      have hab : a ≠ b := fun he => hne (by rw [he])
      exact gridPt_sep hM2 (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
  obtain ⟨u, hu, hu3⟩ := hL
  obtain ⟨θ1, -, -, hθ1⟩ := exists_angle ⟨u, hu⟩
  change circlePoint θ1 = u at hθ1
  let Q : ℕ → E := fun j => circlePoint (θ1 + 2 * Real.pi * j / M)
  have hQS : ∀ j, Q j ∈ S1 := fun j => circlePoint_mem_sphere _
  have hQ0 : Q 0 = u := by
    show circlePoint (θ1 + 2 * Real.pi * ((0 : ℕ) : ℝ) / M) = u
    rw [Nat.cast_zero, mul_zero, zero_div, add_zero, hθ1]
  have hQM : Q M = u := by
    show circlePoint (θ1 + 2 * Real.pi * (M : ℝ) / M) = u
    rw [show θ1 + 2 * Real.pi * (M : ℝ) / M = θ1 + 2 * Real.pi by field_simp,
      circlePoint_add_two_pi, hθ1]
  have hQsep : ∀ a b, a < M → b < M → a ≠ b → d ≤ dist (Q a) (Q b) := by
    intro a b ha hb hab
    show d ≤ dist (circlePoint (θ1 + 2 * Real.pi * a / M)) (circlePoint (θ1 + 2 * Real.pi * b / M))
    rw [dist_rotate]
    exact gridPt_sep hM2 ha hb hab
  have hchord : ∀ a b : ℕ, (b : ℝ) + D ≤ a → (a : ℝ) + D ≤ b + M →
      (1518 : ℝ) / 1000 ≤ dist (Q a) (Q b) := by
    intro a b h1 h2
    have hc2 : Real.pi * 27500 / 100000 ≤ Real.pi / 2 := by linarith
    have e : θ1 + 2 * Real.pi * a / M - (θ1 + 2 * Real.pi * b / M) =
        2 * Real.pi * ((a : ℝ) - b) / M := by ring
    refine le_trans chord_num (chord_ge (by positivity) hc2 ?_ ?_)
    · rw [e, le_div_iff₀ hMpos, hMR]
      rw [hDR] at h1
      nlinarith
    · rw [e, div_le_iff₀ hMpos, hMR]
      rw [hDR, hMR] at h2
      nlinarith
  by_cases hfar : ∃ j, D ≤ j ∧ j + D ≤ M ∧ 3 ≤ F (Q j)
  · obtain ⟨j, hj1, hj2, hj3⟩ := hfar
    have hlate := h.late_late hk (hQS j) hu hj3 hu3
    have hch := hchord j 0 (by simp only [Nat.cast_zero, zero_add]; exact_mod_cast hj1)
      (by simp only [Nat.cast_zero, zero_add]; exact_mod_cast hj2)
    rw [hQ0] at hch
    linarith
  push Not at hfar
  -- the largest late index below `D`, on either side of `u`
  set Sx := (Finset.range D).filter (fun j => 3 ≤ F (Q j)) with hSx
  have hSxne : Sx.Nonempty := ⟨0, by
    rw [hSx, Finset.mem_filter, Finset.mem_range, hQ0]; exact ⟨by omega, hu3⟩⟩
  set x := Sx.max' hSxne with hx
  have hxmem := Finset.mem_filter.mp (Finset.max'_mem Sx hSxne)
  rw [← hx, Finset.mem_range] at hxmem
  have hxmax : ∀ j, j < D → x < j → F (Q j) < 3 := by
    intro j hj hxj
    by_contra hc
    push Not at hc
    have := Finset.le_max' Sx j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hc⟩)
    rw [← hx] at this
    omega
  set Sy := (Finset.range D).filter (fun j => 3 ≤ F (Q (M - j))) with hSy
  have hSyne : Sy.Nonempty := ⟨0, by
    rw [hSy, Finset.mem_filter, Finset.mem_range, Nat.sub_zero, hQM]; exact ⟨by omega, hu3⟩⟩
  set y := Sy.max' hSyne with hy
  have hymem := Finset.mem_filter.mp (Finset.max'_mem Sy hSyne)
  rw [← hy, Finset.mem_range] at hymem
  have hymax : ∀ j, j < D → y < j → F (Q (M - j)) < 3 := by
    intro j hj hyj
    by_contra hc
    push Not at hc
    have := Finset.le_max' Sy j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hc⟩)
    rw [← hy] at this
    omega
  have hearly : ∀ j, x < j → j < M - y → F (Q j) < τ := by
    intro j hxj hjy
    apply hdich _ (hQS j)
    by_cases h1 : j < D
    · exact hxmax j h1 hxj
    by_cases h2 : j + D ≤ M
    · exact hfar j (by omega) h2
    · have := hymax (M - j) (by omega) (by omega)
      rwa [show M - (M - j) = j by omega] at this
  by_cases hn : x + y < D
  · exfalso
    have hinj : Set.InjOn Q (Finset.Ioo x (M - y)) := by
      intro a ha b hb hab
      by_contra hne
      have ha' := Finset.mem_Ioo.mp ha
      have hb' := Finset.mem_Ioo.mp hb
      have := hQsep a b (by omega) (by omega) hne
      rw [hab, dist_self] at this
      linarith
    apply hcount (x + y) hn ((Finset.Ioo x (M - y)).image Q)
    · rw [Finset.card_image_of_injOn hinj, Nat.card_Ioo]
      have e : M - y - x - 1 + (x + y) + 1 = M := by omega
      have e' := congrArg (Nat.cast (R := ℝ)) e
      push_cast at e' ⊢
      linarith
    · intro e he
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
      rw [Finset.mem_Ioo] at hj
      exact ⟨hQS j, hearly j hj.1 hj.2⟩
    · intro e₁ he₁ e₂ he₂ hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he₂
      have ha' := Finset.mem_Ioo.mp ha
      have hb' := Finset.mem_Ioo.mp hb
      have hab : a ≠ b := fun he => hne (by rw [he])
      exact hQsep a b (by omega) (by omega) hab
  push Not at hn
  have hlate := h.late_late hk (hQS (M - y)) (hQS x) hymem.2 hxmem.2
  have hcast : ((M - y : ℕ) : ℝ) = (M : ℝ) - y := by rw [Nat.cast_sub (by omega)]
  have h1 : (x : ℝ) + y + D ≤ M := by exact_mod_cast (show x + y + D ≤ M by omega)
  have h2 : (D : ℝ) ≤ x + y := by exact_mod_cast hn
  have hch := hchord (M - y) x (by rw [hcast]; linarith) (by rw [hcast]; linarith)
  linarith

end Family

/-! ## The generated model -/

/-- The instance of `disk_three_f2f` with the exit `p`. -/
noncomputable def oInst (p : E) : SearchInstance :=
  { instanceOf .disk .one 3 with hidden := p, exits := {p} }

theorem oInst_wf {p : E} (hp : p ∈ S1) :
    WellFormed Models.parts_disk_three_f2f (oInst p) := by
  refine ⟨rfl, ?_, ⟨hp, rfl, rfl, Finset.mem_singleton_self _⟩, by simp [oInst, instanceOf],
    by simp [oInst, instanceOf], ?_,
    trivial, fun h => nomatch h⟩
  · show ({p} : Finset E).card = 1; simp
  · show (∅ : Finset ℕ).card ≤ 0; simp

/-- Every algorithm of `disk_three_f2f` that solves every admitted instance gives a face-to-face
family of runs (the runs of the instances `oInst p`) with deadline `A.T`. -/
theorem three_f2f_runs (A : Models.model_disk_three_f2f.Algo)
    (hsol : ∀ w, Models.model_disk_three_f2f.admits A w → Models.model_disk_three_f2f.Solves A w) :
    F2FRuns A.1.k (fun p => A.1.γ (oInst p) A.1.coins) A.1.T := by
  obtain ⟨hk, hstart, hspeed, -, hcomm, -, -, -⟩ := A.property
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp i
    exact hstart _ (oInst_wf hp) _ i
  · intro p hp i
    exact hspeed _ (oInst_wf hp) i
  · intro p q hp hq
    exact Cone.F2FCausal.of_sameRun fun i s hne =>
      hcomm _ _ (oInst_wf hp) (oInst_wf hq)
        (by show SameShape _ _; simp [SameShape, oInst]) A.1.coins i s hne
  · intro p hp i
    have hS : ∀ i : Fin A.1.k, i.val ∉ (oInst p).faulty → ∃ t, 0 ≤ t ∧ t ≤ A.1.T ∧
        ∃ e ∈ (oInst p).exits, A.1.γ (oInst p) A.1.coins i t = e :=
      hsol ⟨oInst p, oInst_wf hp⟩ hk.symm
    obtain ⟨t, ht0, htT, e, he, het⟩ := hS i (by simp [oInst, instanceOf])
    exact ⟨t, ht0, htT, het.trans (Finset.mem_singleton.mp he)⟩

/-- **`obligation_lb_Czyzowicz2014Evacuating_disk_three_f2f_0`** ([Czyzowicz2014Evacuating]
Lemma 1 and Theorem 5): three face-to-face robots need time `4.518`, exactly as generated. -/
theorem obligation_lb_Czyzowicz2014Evacuating_disk_three_f2f_0 :
    Claims.evacuation.obligation_lb_Czyzowicz2014Evacuating_disk_three_f2f_0
      Models.model_disk_three_f2f Models.model_disk_three_f2f_assumptions := by
  intro A hsol ε hε
  refine ⟨⟨oInst (circlePoint 0), oInst_wf (circlePoint_mem_sphere 0)⟩, ?_⟩
  have hk : A.1.k = 3 := A.property.1
  have hR := three_f2f_runs A hsol
  have hT : (4518 : ℝ) / 1000 ≤ A.1.T := F2FRuns.main3 hR hk
  show _ ≤ A.1.dist.expect (fun _ => A.1.T)
  rw [SearchDistribution.expect_const]
  linarith

end MobilityMatters.Survey.Evacuation.RowsDiskThreeF2f
