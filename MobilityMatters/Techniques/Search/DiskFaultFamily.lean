module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots.Any
public import MobilityMatters.Techniques.Geometry.CircleGrid
public import MobilityMatters.Techniques.Trajectories.Hits
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# The fault families of the disk: `1 + 4π/k` from one silent robot

Moved from `Survey/EvacuationRows/DiskFaultFamily.lean` (hub task 6420; names, namespace and
statements unchanged). The docstring of `Survey/EvacuationRows/DiskFaultLower.lean` describes the
adversary. The proof of `fault_grid_bound` counts points of the plane (`card_mul_le_of_hits`)
instead of the exits of `Survey/EvacuationDisk.lean`; the other proofs are verbatim.

| source | Lean name | status |
|---|---|---|
| [Georgiou2023OptimalCircle] Theorem 1, p. 3, at `f = 1`, over an abstract family of runs | `fault_lower` | PROVED |
| the runs of an admissible algorithm are such a family | `family_of` | PROVED |
-/

namespace MobilityMatters.Survey.EvacuationRows.DiskFaultLower

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.EvacuationDisk.WirelessLower

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "S1" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The runs of the instances `(exit p, faulty robot a)`. -/
structure FaultFamily (k : ℕ) (run : E → Fin k → Fin k → ℝ → E) (T : ℝ) : Prop where
  start : ∀ p ∈ S1, ∀ a i, run p a i 0 = 0
  speed : ∀ p ∈ S1, ∀ a i, SpeedBounded 1 (run p a i)
  agree : ∀ p q a b, p ∈ S1 → q ∈ S1 → ∀ s, 0 ≤ s →
    (∀ j, j ≠ a → ∀ u, 0 ≤ u → u ≤ s → run p a j u ≠ p) →
    (∀ j, j ≠ b → ∀ u, 0 ≤ u → u ≤ s → run q b j u ≠ q) → ∀ i, run p a i s = run q b i s
  reach : ∀ p ∈ S1, ∀ a, ∃ j, j ≠ a ∧ ∃ t, 0 ≤ t ∧ t ≤ T ∧ run p a j t = p

/-- The first time a robot other than `a` is at `p`. -/
theorem first_except {k : ℕ} {γ : Fin k → ℝ → E} {p : E} (hspeed : ∀ i, SpeedBounded 1 (γ i))
    (a : Fin k) (hne : ∃ j, j ≠ a ∧ ∃ t, 0 ≤ t ∧ γ j t = p) :
    ∃ F : ℝ, 0 ≤ F ∧ (∃ j, j ≠ a ∧ γ j F = p) ∧
      ∀ j, j ≠ a → ∀ t, 0 ≤ t → γ j t = p → F ≤ t := by
  classical
  choose! f hf0 hfp hfmin using
    fun i (h : ∃ t, 0 ≤ t ∧ γ i t = p) => hit_spec (hspeed i) h
  let A := Finset.univ.filter (fun j : Fin k => j ≠ a ∧ ∃ t, 0 ≤ t ∧ γ j t = p)
  obtain ⟨j₀, hj₀a, hj₀⟩ := hne
  have hA : A.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀a, hj₀⟩⟩
  obtain ⟨i₀, hi₀A, hi₀min⟩ := A.exists_min_image f hA
  obtain ⟨hi₀a, hi₀⟩ := (Finset.mem_filter.mp hi₀A).2
  refine ⟨f i₀, hf0 i₀ hi₀, ⟨i₀, hi₀a, hfp i₀ hi₀⟩, fun j hja t ht0 ht => ?_⟩
  have hjA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hja, t, ht0, ht⟩
  exact (hi₀min j hjA).trans (hfmin j ⟨t, ht0, ht⟩ t ht0 ht)

/-- **Packing along one walk**: a unit-speed walk from the centre that reaches by the time `T`
every point of a set `V` of the circle, whose points are pairwise `d` apart, has
`|V| · d ≤ T - 1 + d`. -/
theorem card_mul_le_of_hits {γ : ℝ → E} {V : Finset E} {d T : ℝ} (hstart : γ 0 = 0)
    (hspeed : SpeedBounded 1 γ) (hd : 0 < d) (hT : 1 ≤ T)
    (hV : ∀ e ∈ V, e ∈ S1 ∧ ∃ t, 0 ≤ t ∧ t ≤ T ∧ γ t = e)
    (hsep : ∀ e₁ ∈ V, ∀ e₂ ∈ V, e₁ ≠ e₂ → d ≤ dist e₁ e₂) :
    (V.card : ℝ) * d ≤ T - 1 + d := by
  choose! τ hτ0 hτT hτ using fun e he => (hV e he).2
  have h1 : ∀ e ∈ V, 1 ≤ τ e := fun e he =>
    one_le_of_hit hstart hspeed (hV e he).1 (hτ0 e he) (hτ e he)
  have hcard : V.card ≤ (Finset.range (⌊(T - 1) / d⌋₊ + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun e => ⌊(τ e - 1) / d⌋₊) ?_ ?_
    · intro e he
      have he' : e ∈ V := he
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor
        (div_le_div_of_nonneg_right (by linarith [hτT e he']) hd.le))))
    · intro a ha b hb hab
      have ha' : a ∈ V := ha
      have hb' : b ∈ V := hb
      by_contra hne
      have hdist : d ≤ |τ a - τ b| := by
        refine (hsep a ha' b hb' hne).trans ?_
        rw [← hτ a ha', ← hτ b hb', hτ a ha', hτ b hb']
        rcases le_total (τ a) (τ b) with h | h
        · have := hspeed (τ a) (τ b) (hτ0 a ha') h
          rw [hτ a ha', hτ b hb'] at this
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
        · have := hspeed (τ b) (τ a) (hτ0 b hb') h
          rw [hτ a ha', hτ b hb', dist_comm] at this
          rw [abs_of_nonneg (by linarith)]
          linarith
      have hab' : ⌊(τ a - 1) / d⌋₊ = ⌊(τ b - 1) / d⌋₊ := hab
      have a1 := Nat.floor_le (div_nonneg (sub_nonneg.mpr (h1 a ha')) hd.le)
      have a2 := Nat.lt_floor_add_one ((τ a - 1) / d)
      have b1 := Nat.floor_le (div_nonneg (sub_nonneg.mpr (h1 b hb')) hd.le)
      have b2 := Nat.lt_floor_add_one ((τ b - 1) / d)
      rw [hab'] at a1 a2
      rw [le_div_iff₀ hd] at a1 b1
      rw [div_lt_iff₀ hd] at a2 b2
      have : |τ a - τ b| < d := by
        rw [abs_lt]
        constructor <;> linarith
      linarith
  rw [Finset.card_range] at hcard
  have hR : (V.card : ℝ) ≤ (⌊(T - 1) / d⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
  have hfl := Nat.floor_le (div_nonneg (sub_nonneg.mpr hT) hd.le)
  rw [le_div_iff₀ hd] at hfl
  have := mul_le_mul_of_nonneg_right hR hd.le
  linarith

/-- **The finite core**: with `M ≥ 2` equally spaced exits, `2M·d ≤ k(T - 1 + d)`. -/
theorem fault_grid_bound {k : ℕ} (hk : 2 ≤ k) {run : E → Fin k → Fin k → ℝ → E} {T : ℝ}
    (h : FaultFamily k run T) {M : ℕ} (hM2 : 2 ≤ M) :
    2 * (M : ℝ) * (2 * Real.sin (Real.pi / M)) ≤
      (k : ℝ) * (T - 1 + 2 * Real.sin (Real.pi / M)) := by
  classical
  let pt : ℕ → E := gridPt M
  have hpt : ∀ l, pt l ∈ S1 := fun l => gridPt_mem M l
  have hex : ∀ l (a : Fin k), ∃ F : ℝ, 0 ≤ F ∧ (∃ j, j ≠ a ∧ run (pt l) a j F = pt l) ∧
      ∀ j, j ≠ a → ∀ t, 0 ≤ t → run (pt l) a j t = pt l → F ≤ t := by
    intro l a
    obtain ⟨j, hja, t, ht0, -, ht⟩ := h.reach _ (hpt l) a
    exact first_except (h.speed _ (hpt l) a) a ⟨j, hja, t, ht0, ht⟩
  choose G hG0 hGhit hGmin using hex
  have hG1 : ∀ l a, 1 ≤ G l a := by
    intro l a
    obtain ⟨j, -, hj⟩ := hGhit l a
    exact one_le_of_hit (h.start _ (hpt l) a j) (h.speed _ (hpt l) a j) (hpt l) (hG0 l a) hj
  have hGT : ∀ l a, G l a ≤ T := by
    intro l a
    obtain ⟨j, hja, t, ht0, htT, ht⟩ := h.reach _ (hpt l) a
    exact (hGmin l a j hja t ht0 ht).trans htT
  -- the pair found last
  obtain ⟨⟨q, b⟩, hqb, hmax⟩ := Finset.exists_max_image (Finset.range M ×ˢ Finset.univ)
    (fun x : ℕ × Fin k => G x.1 x.2) ⟨⟨0, ⟨0, by omega⟩⟩, by simp; omega⟩
  let R := run (pt q) b
  have agree_first : ∀ l, l < M → ∀ a i, run (pt l) a i (G l a) = R i (G l a) := by
    intro l hl a i
    have hle : G l a ≤ G q b := hmax ⟨l, a⟩ (by simp [hl])
    apply agree_at_limit (h.speed _ (hpt l) a i) (h.speed _ (hpt q) b i)
      (by linarith [hG1 l a])
    intro s hs0 hsG
    apply h.agree _ _ a b (hpt l) (hpt q) s hs0
    · intro j hja u hu0 hus hu
      have := hGmin l a j hja u hu0 hu
      linarith
    · intro j hjb u hu0 hus hu
      have := hGmin q b j hjb u hu0 hu
      linarith
  set Tq := G q b
  have hTq1 : 1 ≤ Tq := hG1 q b
  have hTqT : Tq ≤ T := hGT q b
  -- in the run `R`, every grid exit is reached, by `Tq`, by a robot other than `a`
  have hvis : ∀ l, l < M → ∀ a : Fin k, ∃ j, j ≠ a ∧ ∃ t, 0 ≤ t ∧ t ≤ Tq ∧ R j t = pt l := by
    intro l hl a
    obtain ⟨j, hja, hj⟩ := hGhit l a
    refine ⟨j, hja, G l a, hG0 l a, hmax ⟨l, a⟩ (by simp [hl]), ?_⟩
    rw [← agree_first l hl a j, hj]
  -- the grid
  set d : ℝ := 2 * Real.sin (Real.pi / (M : ℝ)) with hd
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hdpos : 0 < d := by
    have : Real.pi / (M : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hMpos]
      have : (2 : ℝ) ≤ M := by exact_mod_cast hM2
      nlinarith [Real.pi_pos]
    have := Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hMpos) this
    rw [hd]; linarith
  let P : Finset E := (Finset.range M).image pt
  have hinj : Set.InjOn pt (Finset.range M) := by
    intro a ha b hb hab
    by_contra hne
    have hs := gridPt_sep hM2 (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hne
    have : gridPt M a = gridPt M b := hab
    rw [this, dist_self] at hs
    linarith
  have hPcard : P.card = M := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsepP : ∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁ ≠ e₂ → d ≤ dist e₁ e₂ := by
    intro e₁ he₁ e₂ he₂ hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he₂
    have hab : a ≠ b := fun h' => hne (by rw [h'])
    exact gridPt_sep hM2 (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
  -- what each robot reaches by `Tq`
  let V : Fin k → Finset E := fun i =>
    P.filter (fun e => ∃ t, 0 ≤ t ∧ t ≤ Tq ∧ R i t = e)
  have hpack : ∀ i, ((V i).card : ℝ) * d ≤ Tq - 1 + d := by
    intro i
    refine card_mul_le_of_hits (h.start _ (hpt q) b i) (h.speed _ (hpt q) b i) hdpos hTq1
      (fun e he => ?_) (fun e₁ he₁ e₂ he₂ => hsepP e₁ (Finset.mem_filter.mp he₁).1 e₂
        (Finset.mem_filter.mp he₂).1)
    obtain ⟨heP, ht⟩ := Finset.mem_filter.mp he
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp heP
    exact ⟨hpt l, ht⟩
  -- every exit of the grid is in two of the `V i`
  have htwo : ∀ e ∈ P, 2 ≤ (Finset.univ.filter (fun i => e ∈ V i)).card := by
    intro e he
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp he
    have hl' := Finset.mem_range.mp hl
    obtain ⟨j₁, -, t₁, h₁0, h₁T, h₁⟩ := hvis l hl' ⟨0, by omega⟩
    obtain ⟨j₂, hj₂, t₂, h₂0, h₂T, h₂⟩ := hvis l hl' j₁
    have hm₁ : j₁ ∈ Finset.univ.filter (fun i => pt l ∈ V i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨he, t₁, h₁0, h₁T, h₁⟩⟩
    have hm₂ : j₂ ∈ Finset.univ.filter (fun i => pt l ∈ V i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨he, t₂, h₂0, h₂T, h₂⟩⟩
    exact Finset.one_lt_card_iff.mpr ⟨j₁, j₂, hm₁, hm₂, hj₂.symm⟩
  have hsum : 2 * P.card ≤ ∑ i, (V i).card := by
    have e1 : ∑ i, (V i).card = ∑ e ∈ P, (Finset.univ.filter (fun i => e ∈ V i)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
      congr 1
      ext e
      simp only [Finset.mem_inter, V, Finset.mem_filter]
      tauto
    rw [e1, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum htwo
  have hsumR : 2 * (M : ℝ) ≤ ∑ i, ((V i).card : ℝ) := by
    have : ((2 * P.card : ℕ) : ℝ) ≤ ((∑ i, (V i).card : ℕ) : ℝ) := by exact_mod_cast hsum
    push_cast at this
    rw [hPcard] at this
    exact this
  have hsum' : (∑ i, ((V i).card : ℝ)) * d ≤ (k : ℝ) * (Tq - 1 + d) := by
    rw [Finset.sum_mul]
    calc ∑ i, ((V i).card : ℝ) * d ≤ ∑ _i : Fin k, (Tq - 1 + d) :=
          Finset.sum_le_sum fun i _ => hpack i
      _ = (k : ℝ) * (Tq - 1 + d) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  calc 2 * (M : ℝ) * d ≤ (∑ i, ((V i).card : ℝ)) * d :=
        mul_le_mul_of_nonneg_right hsumR hdpos.le
    _ ≤ (k : ℝ) * (Tq - 1 + d) := hsum'
    _ ≤ (k : ℝ) * (T - 1 + d) := mul_le_mul_of_nonneg_left (by linarith) hk0

/-- **The limit**: the grid bounds for every `M` give `1 + 4π/k ≤ T`. -/
theorem lower_of_grid {k : ℕ} (hk : 1 ≤ k) {T : ℝ}
    (h : ∀ M : ℕ, 2 ≤ M → 2 * (M : ℝ) * (2 * Real.sin (Real.pi / M)) ≤
      (k : ℝ) * (T - 1 + 2 * Real.sin (Real.pi / M))) :
    1 + 4 * Real.pi / k ≤ T := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  by_contra hlt
  push_neg at hlt
  set ε := 1 + 4 * Real.pi / k - T with hε
  have hεpos : 0 < ε := by linarith
  let M : ℕ := max 4 ⌈72 / ε⌉₊
  have hM4 : (4 : ℝ) ≤ M := by
    have : 4 ≤ M := le_max_left _ _
    exact_mod_cast this
  have hMε : 72 ≤ (M : ℝ) * ε := by
    have h1 : 72 / ε ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    rwa [div_le_iff₀ hεpos] at h1
  have hMpos : (0 : ℝ) < M := by linarith
  have hb := h M (by exact_mod_cast (show (2 : ℝ) ≤ M by linarith))
  set x := Real.pi / (M : ℝ) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_iff₀ hMpos]; linarith
  have hsin_lo := Real.sin_gt_sub_cube hx0
  have hsin_hi := Real.sin_le hx0.le
  have hMx : (M : ℝ) * x = Real.pi := by rw [hx]; field_simp
  -- `4M sin x ≥ 4π - π x²`
  have hlo : 4 * Real.pi - Real.pi * x ^ 2 ≤ 4 * (M : ℝ) * Real.sin x := by
    have : 4 * (M : ℝ) * (x - x ^ 3 / 6) = 4 * Real.pi - 2 / 3 * Real.pi * x ^ 2 := by
      rw [show 4 * (M : ℝ) * (x - x ^ 3 / 6) =
        4 * ((M : ℝ) * x) - 2 / 3 * ((M : ℝ) * x) * x ^ 2 by ring, hMx]
    have h2 := mul_le_mul_of_nonneg_left hsin_lo.le (by positivity : (0 : ℝ) ≤ 4 * (M : ℝ))
    rw [this] at h2
    nlinarith [sq_nonneg x]
  have hkT : (k : ℝ) * (T - 1) = 4 * Real.pi - k * ε := by
    rw [hε]; field_simp; ring
  -- `k ε ≤ π x² + 2 k x`
  have hkε : (k : ℝ) * ε ≤ Real.pi * x ^ 2 + 2 * k * x := by
    have : 2 * (M : ℝ) * (2 * Real.sin x) = 4 * (M : ℝ) * Real.sin x := by ring
    have h2 : (k : ℝ) * (T - 1 + 2 * Real.sin x) ≤ (k : ℝ) * (T - 1) + 2 * k * x := by
      have := mul_le_mul_of_nonneg_left hsin_hi (by positivity : (0 : ℝ) ≤ 2 * k)
      nlinarith
    linarith
  -- multiply by `M`: `k M ε ≤ π² x + 2kπ ≤ 4π + 8k < 72 k`
  have hx14 : x ≤ 1 := hx1
  have hfin : (k : ℝ) * ((M : ℝ) * ε) ≤ Real.pi * Real.pi * x + 2 * k * Real.pi := by
    have := mul_le_mul_of_nonneg_left hkε hMpos.le
    have e : (M : ℝ) * (Real.pi * x ^ 2 + 2 * k * x) =
        Real.pi * ((M : ℝ) * x) * x + 2 * k * ((M : ℝ) * x) := by ring
    rw [e, hMx] at this
    nlinarith
  have : (k : ℝ) * 72 ≤ (k : ℝ) * ((M : ℝ) * ε) := mul_le_mul_of_nonneg_left hMε (by positivity)
  have hpix : Real.pi * Real.pi * x ≤ 16 := by
    have : Real.pi * Real.pi ≤ 16 := by nlinarith
    nlinarith
  nlinarith

/-- **The lower bound of a fault family**: `1 + 4π/k ≤ T`. -/
theorem fault_lower {k : ℕ} (hk : 2 ≤ k) {run : E → Fin k → Fin k → ℝ → E} {T : ℝ}
    (h : FaultFamily k run T) : 1 + 4 * Real.pi / k ≤ T :=
  lower_of_grid (by omega) fun _ hM => fault_grid_bound hk h hM

/-! ## The fault families of the generated models -/

/-- The instance with the exit `p` and the faulty robot `a` (with no claims: a silent
Byzantine robot, or a crashed one). -/
noncomputable def fInst (k : ℕ) (p : E) (a : ℕ) : SearchInstance :=
  { instanceOf .disk .one k with hidden := p, exits := {p}, faulty := {a} }

/-- The instances `fInst k p a` of the one-exit disk variants are well formed. For a parts record `P` with the disk domain, one exit, any team size and fault budget `1`, a team `k ≥ 1`, an exit `p` on the unit circle and a faulty robot `a`, well-formedness reduces to the speed-profile hypothesis `hspd` and the weight condition `hwt`, which the caller must supply; the team size, the single exit, the disk position of `p` and the budget `|{a}| = 1` are proved here. Used by `family_of`, the `*_deadline` theorems of `EvacuationRows.DiskFaultLower` and `Evacuation.Rows.DiskSearchByzantine`, and `DiskF2FLower`. -/
theorem fInst_wf {P : Parts} (hd : P.domain = Family.Domain.Disk.meaning)
    (he : P.exits = Family.Exits.One.meaning) (hr : P.robots = Family.Robots.Any.meaning)
    (hb : P.budget = 1) {k : ℕ} (hk : 1 ≤ k) {p : E} (hp : p ∈ S1) (a : ℕ)
    (hspd : P.speeds.profile (P.domain.speedRange P.goal.everyRobot) (fInst k p a).speeds)
    (hwt : P.goal.weightOk (fInst k p a)) : WellFormed P (fInst k p a) := by
  refine ⟨?_, ?_, ?_, hk, hk, ?_, hspd, hwt⟩
  · rw [hr]; exact hk
  · rw [he]; show ({p} : Finset E).card = 1; simp
  · rw [hd]; exact ⟨hp, rfl, rfl, Finset.mem_singleton_self _⟩
  · rw [hb]; show ({a} : Finset ℕ).card ≤ 1; simp

/-- Any two instances `fInst k p a` and `fInst k q b` have the same shape up to faults: they differ only in the exit and the faulty robot. This is what lets the generated causality condition compare the runs of two different instances. Used by `family_of` here and by `DiskF2FLower` and `DiskThreeCrashLower`. -/
theorem fInst_shape (k : ℕ) (p q : E) (a b : ℕ) :
    SameShapeUpToFaults (fInst k p a) (fInst k q b) := by
  simp [SameShapeUpToFaults, fInst]

/-- **The news of a crash or a silent Byzantine robot is a discovery by a non-faulty robot.** -/
theorem news_found {F : Model.Faults.Meaning}
    (hf : F = Model.Faults.Crash.meaning ∨ F = Model.Faults.Byzantine.meaning)
    {L : Model.Communication.LearnsRel}
    {A : SearchStrategy} {k : ℕ} {p q : E} {a b : ℕ} {j i : Fin A.k} {u s : ℝ} (hu : 0 ≤ u)
    (h : F.newsReaches L A (fInst k p a) (fInst k q b) A.coins j i u s) :
    (j.val ≠ a ∧ ∃ u', 0 ≤ u' ∧ u' ≤ u ∧ A.γ (fInst k p a) A.coins j u' = p) ∨
      (j.val ≠ b ∧ ∃ u', 0 ≤ u' ∧ u' ≤ u ∧ A.γ (fInst k q b) A.coins j u' = q) := by
  rcases hf with rfl | rfl
  · rcases h with ⟨-, hj, hF⟩ | ⟨-, hj, hF⟩
    · exact Or.inl ⟨fun h => hj (by simp [fInst, h]), hF⟩
    · exact Or.inr ⟨fun h => hj (by simp [fInst, h]), hF⟩
  · have hm := h.2
    simp only [Model.Faults.Byzantine.message] at hm
    change (if j.val ∈ ({a} : Finset ℕ) then (none : Option E) else
        if A.γ (fInst k p a) A.coins j u = p then some p else none) ≠
      (if j.val ∈ ({b} : Finset ℕ) then (none : Option E) else
        if A.γ (fInst k q b) A.coins j u = q then some q else none) at hm
    by_cases h1 : j.val ≠ a ∧ A.γ (fInst k p a) A.coins j u = p
    · exact Or.inl ⟨h1.1, u, hu, le_rfl, h1.2⟩
    by_cases h2 : j.val ≠ b ∧ A.γ (fInst k q b) A.coins j u = q
    · exact Or.inr ⟨h2.1, u, hu, le_rfl, h2.2⟩
    exfalso
    apply hm
    have e1 : (if j.val ∈ ({a} : Finset ℕ) then (none : Option E) else
        if A.γ (fInst k p a) A.coins j u = p then some p else none) = none := by
      split_ifs with ha hγ
      · rfl
      · exact absurd ⟨fun h => ha (Finset.mem_singleton.mpr h), hγ⟩ h1
      · rfl
    have e2 : (if j.val ∈ ({b} : Finset ℕ) then (none : Option E) else
        if A.γ (fInst k q b) A.coins j u = q then some q else none) = none := by
      split_ifs with hb hγ
      · rfl
      · exact absurd ⟨fun h => hb (Finset.mem_singleton.mpr h), hγ⟩ h2
      · rfl
    rw [e1, e2]

/-- **The fault family of an admissible algorithm**, in a disk variant with one exit, crash
or Byzantine faults of budget `1`, from the reach of its exits. -/
theorem family_of {P : Parts} (hd : P.domain = Family.Domain.Disk.meaning)
    (he : P.exits = Family.Exits.One.meaning) (hr : P.robots = Family.Robots.Any.meaning)
    (hb : P.budget = 1)
    (hf : P.faults = Model.Faults.Crash.meaning ∨ P.faults = Model.Faults.Byzantine.meaning)
    (hs : P.speeds = Model.Speeds.Equal.meaning) (hst : P.goal.startOk = Goal.commonStart)
    (hspd : P.speeds.profile (P.domain.speedRange P.goal.everyRobot) (fun _ => 1))
    (hwt : ∀ w : SearchInstance, w.weight = 1 → P.goal.weightOk w)
    (A : SearchStrategy) (hA : Admissible P A) (hk : 1 ≤ A.k)
    (hreach : ∀ p ∈ S1, ∀ a : Fin A.k, ∃ j, j ≠ a ∧ ∃ t, 0 ≤ t ∧ t ≤ A.T ∧
      A.γ (fInst A.k p a.val) A.coins j t = p) :
    FaultFamily A.k (fun p a => A.γ (fInst A.k p a.val) A.coins) A.T := by
  obtain ⟨-, hstart, hspeed, -, hcomm, -, -, -⟩ := hA
  rw [hst] at hstart
  have hwf : ∀ p ∈ S1, ∀ a : ℕ, WellFormed P (fInst A.k p a) :=
    fun p hp a => fInst_wf hd he hr hb hk hp a hspd (hwt _ rfl)
  refine ⟨?_, ?_, ?_, hreach⟩
  · intro p hp a i
    exact hstart _ (hwf p hp a.val) _ i
  · intro p hp a i
    have h := hspeed _ (hwf p hp a.val)
    rw [hs] at h
    exact h i
  · intro p q a b hp hq s hs0 hnp hnq i
    by_contra hne
    have hshape : P.faults.shape (fInst A.k p a.val) (fInst A.k q b.val) := by
      rcases hf with h | h <;> rw [h] <;> exact fInst_shape _ _ _ _ _
    obtain ⟨j, u, hu0, hus, hnews⟩ :=
      hcomm _ _ (hwf p hp a.val) (hwf q hq b.val) hshape A.coins i s hne
    rcases news_found hf hu0 hnews with ⟨hja, u', hu'0, hu'u, hu'⟩ | ⟨hjb, u', hu'0, hu'u, hu'⟩
    · exact hnp j (fun h => hja (h ▸ rfl)) u' hu'0 (hu'u.trans hus) hu'
    · exact hnq j (fun h => hjb (h ▸ rfl)) u' hu'0 (hu'u.trans hus) hu'

/-- A robot other than `a`, in a team of at least two. -/
theorem exists_other {k : ℕ} (hk : 2 ≤ k) (a : Fin k) : ∃ j : Fin k, j ≠ a := by
  by_cases h : a.val = 0
  · exact ⟨⟨1, by omega⟩, fun h' => by have := congrArg Fin.val h'; simp at this; omega⟩
  · exact ⟨⟨0, by omega⟩, fun h' => by have := congrArg Fin.val h'; simp at this; omega⟩

end MobilityMatters.Survey.EvacuationRows.DiskFaultLower
