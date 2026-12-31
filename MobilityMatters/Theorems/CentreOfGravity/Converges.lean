module

public import MobilityMatters.Theorems.CentreOfGravity.Round
public import MobilityMatters.Specs.Plane
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Go to COG in full ASYNC converges, also with crashes: the abstract runs

Shared by the rows of `convergence/async` (`GravitationalAsync.lean`, hub task 136) and of
`k-grouping/equal-groups` (`KGrouping/EqualGroupsPart.lean`, hub task 6837).  The first part was
moved from `GravitationalAsync.lean` without change (names, statements and proofs).

The crash theorem is about the abstract runs `CogRun` (`Theorems/CentreOfGravity/Hull.lean`) in which, from a
time on, the robots outside a set `A` stand still.  Every *Look* of a robot of `A` puts its
destination nearer to the centre of gravity `h` of the robots outside `A` by a fixed factor
(`cog_near`, `look_near`), so the robots of `A` converge to `h`.

| source | Lean name | status |
|---|---|---|
| [Cohen2005Gravitational], proof of Theorem 2.9 (p. 1523): `Ψ → 0` | `CogRun.Psi_small` | PROVED |
| [Cohen2005Gravitational] Theorem 2.9 (p. 1523), abstract runs in the plane | `CogRun.converges` | PROVED |
| [Efrima2009Partition] p. 1360, Go_to_COG "is known to be n-fault-tolerant", read in ASYNC; the source cites it without a timing model and gives no proof | `CogRun.converges_crash` | PROVED on the abstract runs, if at least one robot crashes |
-/

namespace MobilityMatters.Survey.Convergence.Gravitational

open MobilityMatters.Plane

noncomputable section

namespace CogRun

variable {N : ℕ} {δ : ℝ}

/-! ## Theorem 2.9 -/

/-- `Ψ` never increases (Lemma 2.4, summed over the coordinates). -/
theorem Psi_antitone (r : CogRun N δ) (hN : 2 ≤ N) : Antitone r.Psi :=
  fun _ _ h => add_le_add (r.psi_antitone hN 0 h) (r.psi_antitone hN 1 h)

/-- `h⁽ᵛ⁾ ≤ Ψ` (Lemma 2.5). -/
theorem width_le_Psi (r : CogRun N δ) (hN : 2 ≤ N) (t : ℕ) (ν : Fin 2) :
    r.width t ν ≤ r.Psi t := by
  have h0 := r.width_le_psi t 0
  have h1 := r.width_le_psi t 1
  have w0 := r.width_nonneg (by omega) t 0
  have w1 := r.width_nonneg (by omega) t 1
  unfold Psi
  fin_cases ν
  · show r.width t 0 ≤ _; linarith
  · show r.width t 1 ≤ _; linarith

/-- `Ψ` gets below every `ε > 0`. -/
theorem Psi_small (r : CogRun N δ) (hN : 2 ≤ N) (hδ : 0 < δ) (hfair : r.Fair) :
    ∀ ε > 0, ∃ T, r.Psi T < ε := by
  intro ε hε
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set d := min (ε / (32 * (N : ℝ) ^ 2)) (δ / (4 * Real.sqrt 2 * N)) with hd_def
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have step : ∀ n : ℕ, ∃ T, r.Psi T ≤ r.Psi 0 - n * d := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨T, hT⟩ := ih
      obtain ⟨t, -, ht⟩ := r.Psi_round hN hδ hfair T
      have hle : d ≤ min (r.Psi T / (32 * (N : ℝ) ^ 2)) (δ / (4 * Real.sqrt 2 * N)) :=
        min_le_min (div_le_div_of_nonneg_right (hcon T) (by positivity)) le_rfl
      exact ⟨t, by push_cast; linarith⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (r.Psi 0 / d)
  obtain ⟨T, hT⟩ := step n
  have h1 : r.Psi 0 < n * d := by rwa [div_lt_iff₀ hd] at hn
  have h2 := hcon T
  linarith

/-- The distance in the plane is at most the sum of the coordinate gaps. -/
theorem dist_le_abs_add_abs (p q : P) : dist p q ≤ |p 0 - q 0| + |p 1 - q 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [sq_abs, sq_abs]
  nlinarith [abs_nonneg (p 0 - q 0), abs_nonneg (p 1 - q 1), sq_abs (p 0 - q 0),
    sq_abs (p 1 - q 1)]

/-- **Theorem 2.9** of [Cohen2005Gravitational], for the abstract runs in the plane. -/
theorem converges (r : CogRun N δ) (hN : 2 ≤ N) (hδ : 0 < δ) (hfair : r.Fair) :
    Specs.Converges r.x := by
  have hN0 : 0 < N := by omega
  have i0 : Fin N := ⟨0, hN0⟩
  have hbdd : ∀ ν, BddAbove (Set.range fun t => r.bot t ν) := fun ν =>
    ⟨r.top 0 ν, by
      rintro _ ⟨t, rfl⟩
      exact (r.bot_le t ν i0).1.trans (r.slab_of_le ν (Nat.zero_le t) i0).1.2⟩
  let p : P := WithLp.toLp 2 (fun ν : Fin 2 => ⨆ t, r.bot t ν)
  have hp : ∀ ν T, r.bot T ν ≤ p ν ∧ p ν ≤ r.top T ν := by
    intro ν T
    refine ⟨le_ciSup (hbdd ν) T, ciSup_le fun s => ?_⟩
    rcases le_total s T with hs | hs
    · exact (r.bot_monotone hN0 ν hs).trans ((r.bot_le T ν i0).1.trans (r.le_top T ν i0).1)
    · exact (r.bot_le s ν i0).1.trans (r.slab_of_le ν hs i0).1.2
  refine ⟨p, fun ε hε => ?_⟩
  obtain ⟨T, hT⟩ := r.Psi_small hN hδ hfair (ε / 2) (by linarith)
  refine ⟨T, fun t ht i => ?_⟩
  have hc : ∀ ν, |r.x t i ν - p ν| < ε / 2 := by
    intro ν
    have h1 := (r.slab_of_le ν ht i).1
    have h2 := hp ν T
    have h3 := r.width_le_Psi hN T ν
    unfold width at h3
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  calc dist (r.x t i) p ≤ |r.x t i 0 - p 0| + |r.x t i 1 - p 1| := dist_le_abs_add_abs _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hc 0) (hc 1)
    _ = ε := by ring

/-! ## Crashes -/

/-- The centre of gravity is a factor `1 - 1/N` nearer to the centre `h` of the crashed robots. -/
theorem cog_near {y : Config N} {A : Finset (Fin N)} (hA : A.card + 1 ≤ N) {h : P} {R : ℝ}
    (hR : 0 ≤ R) (hin : ∀ i ∈ A, dist (y i) h ≤ R) (hs : ∑ i ∈ Aᶜ, (y i - h) = 0) :
    dist (cog y) h ≤ (1 - (N : ℝ)⁻¹) * R := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have e : cog y - h = (N : ℝ)⁻¹ • ∑ i ∈ A, (y i - h) := by
    have h3 := Finset.sum_add_sum_compl A fun i => y i - h
    rw [hs, add_zero] at h3
    rw [h3, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, cog,
      smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hN.ne', one_smul]
  have h1 : ‖∑ i ∈ A, (y i - h)‖ ≤ A.card * R := by
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun i hi => by simpa [dist_eq_norm] using hin i hi
  have h2 : (A.card : ℝ) ≤ N - 1 := by
    have : ((A.card + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hA
    push_cast at this; linarith
  rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg (inv_pos.2 hN).le]
  calc (N : ℝ)⁻¹ * ‖∑ i ∈ A, (y i - h)‖ ≤ (N : ℝ)⁻¹ * ((N - 1) * R) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2 hR)) (inv_pos.2 hN).le
    _ = _ := by field_simp

/-- One Look: the new destination is nearer to `h` by a fixed factor. -/
theorem look_near {x g c h : P} {R R0 q : ℝ} (hq : 0 ≤ q) (hR : 0 ≤ R)
    (hR0 : R ≤ R0) (h0 : 0 < R0) (hx : dist x h ≤ R) (hc : dist c h ≤ (1 - q) * R)
    (hg : g ∈ segment ℝ x c) (hf : g = c ∨ δ ≤ dist x g) :
    dist g h ≤ (1 - min 1 (δ / (2 * R0)) * q) * R := by
  set θ := min 1 (δ / (2 * R0))
  have hqR : 0 ≤ q * R := mul_nonneg hq hR
  rcases hf with rfl | hf
  · have := mul_le_mul_of_nonneg_right (min_le_left 1 (δ / (2 * R0))) hqR
    refine hc.trans ?_
    change θ * (q * R) ≤ _ at this
    nlinarith
  · obtain ⟨u, s, hu, hs, hus, rfl⟩ := hg
    have hu' : u = 1 - s := by linarith
    subst hu'
    have e1 : dist x ((1 - s) • x + s • c) = s * dist x c := by
      rw [dist_eq_norm, dist_eq_norm, show x - ((1 - s) • x + s • c) = s • (x - c) by module,
        norm_smul, Real.norm_of_nonneg hs]
    have hxc : dist x c ≤ 2 * R0 := by
      have := dist_triangle_right x c h
      nlinarith
    have hθ : θ ≤ s := (min_le_right _ _).trans (by
      rw [div_le_iff₀ (by positivity)]
      rw [e1] at hf
      exact hf.trans (mul_le_mul_of_nonneg_left hxc hs))
    have e2 : dist ((1 - s) • x + s • c) h ≤ (1 - s) * dist x h + s * dist c h := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
        show (1 - s) • x + s • c - h = (1 - s) • (x - h) + s • (c - h) by module]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg hu]
    have := mul_le_mul_of_nonneg_right hθ hqR
    have a1 := mul_le_mul_of_nonneg_left hx hu
    have a2 := mul_le_mul_of_nonneg_left hc hs
    nlinarith

/-- **Go_to_COG in full ASYNC with crashes**: from a time on the robots outside `A` stand still,
at least one; the robots of `A` are fair.  Then those converge to the centre of gravity `h` of the
robots outside `A`. -/
theorem converges_crash (r : CogRun N δ) (hδ : 0 < δ) (A : Finset (Fin N)) (hA : A.card + 1 ≤ N)
    (T0 : ℕ) (h : P) (hfix : ∀ t ≥ T0, ∀ i ∉ A, r.x t i = r.x T0 i ∧ r.looker t ≠ some i)
    (hh : ∑ i ∈ Aᶜ, (r.x T0 i - h) = 0)
    (hfair : ∀ i ∈ A, ∀ T, ∃ a ≥ T, r.looker a = some i ∧ ∃ b > a, r.x b i = r.γ b i) :
    ∀ ε > 0, ∃ T, ∀ t ≥ T, ∀ i ∈ A, dist (r.x t i) h < ε := by
  classical
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsum : ∀ t ≥ T0, ∑ i ∈ Aᶜ, (r.x t i - h) = 0 := fun t ht => by
    rw [← hh]; exact Finset.sum_congr rfl fun i hi => by
      rw [(hfix t ht i (Finset.mem_compl.1 hi)).1]
  let In : ℝ → ℕ → Prop := fun R t => ∀ i ∈ A, dist (r.x t i) h ≤ R ∧ dist (r.γ t i) h ≤ R
  obtain ⟨R0, h0, hR0⟩ : ∃ R0 > 0, In R0 T0 := by
    refine ⟨1 + ∑ i, (dist (r.x T0 i) h + dist (r.γ T0 i) h), by positivity, fun i _ => ?_⟩
    have := Finset.single_le_sum (f := fun i => dist (r.x T0 i) h + dist (r.γ T0 i) h)
      (fun i _ => by positivity) (Finset.mem_univ i)
    have a := dist_nonneg (x := r.x T0 i) (y := h)
    have b := dist_nonneg (x := r.γ T0 i) (y := h)
    constructor <;> linarith
  set κ := 1 - min 1 (δ / (2 * R0)) * (N : ℝ)⁻¹ with hκ
  have hθ0 : 0 < min 1 (δ / (2 * R0)) := lt_min one_pos (by positivity)
  have hN1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N by omega))
  have hκ1 : κ < 1 := by have := mul_pos hθ0 (inv_pos.2 hN); linarith
  have hκ0 : 0 ≤ κ := by
    have := mul_le_mul (min_le_left 1 (δ / (2 * R0))) hN1 (inv_pos.2 hN).le zero_le_one
    linarith
  -- a destination chosen by a Look of a robot of `A`
  have look : ∀ R, 0 ≤ R → R ≤ R0 → ∀ t ≥ T0, In R t → ∀ i ∈ A, r.looker t = some i →
      dist (r.γ (t + 1) i) h ≤ κ * R := fun R hR hR' t ht hI i hi hl =>
    look_near (inv_pos.2 hN).le hR hR' h0 (hI i hi).1
      (cog_near hA hR (fun j hj => (hI j hj).1) (hsum t ht)) (r.look_seg t i hl) (r.look_far t i hl)
  have xstep : ∀ ρ t i, dist (r.x t i) h ≤ ρ → dist (r.γ t i) h ≤ ρ →
      dist (r.x (t + 1) i) h ≤ ρ := by
    intro ρ t i h1 h2
    cases hl : r.looker t with
    | none => exact (convex_closedBall h ρ).segment_subset h1 h2 (r.move_seg t hl i)
    | some j => rw [r.look_x t j hl]; exact h1
  have gstep : ∀ t i, r.looker t ≠ some i → r.γ (t + 1) i = r.γ t i := by
    intro t i hne
    cases hl : r.looker t with
    | none => rw [r.move_γ t hl]
    | some j => exact r.look_other t j i hl (fun e => hne (by rw [hl, e]))
  have keep : ∀ R, 0 ≤ R → R ≤ R0 → ∀ s ≥ T0, In R s → ∀ t ≥ s, In R t := by
    intro R hR hR' s hs hI t ht
    induction t, ht using Nat.le_induction with
    | base => exact hI
    | succ t ht ih =>
      intro i hi
      refine ⟨xstep R t i (ih i hi).1 (ih i hi).2, ?_⟩
      by_cases hl : r.looker t = some i
      · exact (look R hR hR' t (hs.trans ht) ih i hi hl).trans (by nlinarith)
      · rw [gstep t i hl]; exact (ih i hi).2
  have round : ∀ R, 0 ≤ R → R ≤ R0 → ∀ s ≥ T0, In R s → ∃ u ≥ T0, In (κ * R) u := by
    intro R hR hR' s hs hI
    have hK := keep R hR hR' s hs hI
    have one : ∀ i ∈ A, ∃ T, ∀ t ≥ T, dist (r.x t i) h ≤ κ * R ∧ dist (r.γ t i) h ≤ κ * R := by
      intro i hi
      obtain ⟨a, ha, hla, b, hb, hxb⟩ := hfair i hi s
      have hγ : ∀ t ≥ a + 1, dist (r.γ t i) h ≤ κ * R := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => exact look R hR hR' a (hs.trans ha) (hK a ha) i hi hla
        | succ t ht ih =>
          by_cases hl : r.looker t = some i
          · exact look R hR hR' t (by omega) (hK t (by omega)) i hi hl
          · rw [gstep t i hl]; exact ih
      refine ⟨b, fun t ht => ⟨?_, hγ t (by omega)⟩⟩
      induction t, ht using Nat.le_induction with
      | base => rw [hxb]; exact hγ b (by omega)
      | succ t ht ih => exact xstep _ t i ih (hγ t (by omega))
    choose! T hT using one
    exact ⟨T0 + ∑ i, T i, by omega, fun i hi => hT i hi _ (by
      have := Finset.single_le_sum (f := T) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega)⟩
  have iter : ∀ n : ℕ, ∃ u ≥ T0, In (κ ^ n * R0) u := by
    intro n
    induction n with
    | zero => exact ⟨T0, le_rfl, by simpa using hR0⟩
    | succ n ih =>
      obtain ⟨u, hu, hI⟩ := ih
      have := round (κ ^ n * R0) (by positivity)
        (mul_le_of_le_one_left h0.le (pow_le_one₀ hκ0 hκ1.le)) u hu hI
      rwa [← mul_assoc, ← pow_succ'] at this
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / R0 by positivity) hκ1
  obtain ⟨u, hu, hI⟩ := iter n
  have hlt : κ ^ n * R0 < ε := by rwa [lt_div_iff₀ h0] at hn
  exact ⟨u, fun t ht i hi => ((keep _ (by positivity)
    (mul_le_of_le_one_left h0.le (pow_le_one₀ hκ0 hκ1.le)) u hu hI t ht i hi).1).trans_lt hlt⟩

end CogRun

end

end MobilityMatters.Survey.Convergence.Gravitational
