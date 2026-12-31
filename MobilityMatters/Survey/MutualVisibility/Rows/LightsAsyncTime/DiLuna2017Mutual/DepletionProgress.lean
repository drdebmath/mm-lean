module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.DiLuna2017Mutual.View
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC rigid ([DiLuna2017Mutual]): an inner robot can go to the boundary

Hub task #1862, part (D) of the argument in `Program.lean`.  When all robots of the boundary show
`Ext`, take the inner robot nearest to a supporting line, the last one of its row, and a point of the
line near its foot.  It is a depletion target (`Program.Dep`).

| source | Lean name | status |
|---|---|---|
| the inner robot nearest to a supporting line, last in its row | `nearest` | PROVED |
| its foot is strictly between two robots of the line | `foot_between` | PROVED |
| some inner robot has a target (our counterpart of the progress part of [DiLuna2017Mutual] Lemma 4.4, for the rule T6) | `dep_exists` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.DepletionProgress

open MobilityMatters MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Program
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Run
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.View
open Filter Topology

variable {k : ℕ} {c : Config k}

theorem ev_neg {u : ℝ} (v : ℝ) (hu : u < 0) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), u + δ * v < 0 := by
  have h : Continuous fun δ : ℝ => u + δ * v := by fun_prop
  have h1 : Tendsto (fun δ : ℝ => u + δ * v) (𝓝 0) (𝓝 (u + 0 * v)) := h.tendsto 0
  rw [zero_mul, add_zero] at h1
  exact (h1.eventually (gt_mem_nhds hu)).filter_mono nhdsWithin_le_nhds

/-- **The inner robot nearest to a supporting line**, and the last of its row: its distance `H` to
the line is the least distance of an inner robot to a supporting line. -/
theorem nearest {e : Fin k} (he : ¬ Supp c e) : ∃ (p : Fin k) (n : P) (H : ℝ), ¬ Supp c p ∧
    ‖n‖ = 1 ∧ 0 < H ∧ (∀ j, inner ℝ (c j - c p) n ≤ H) ∧
    (∀ m : P, ‖m‖ = 1 → ∃ j, H ≤ inner ℝ (c j - c p) m) ∧
    (∀ z, ¬ Supp c z → inner ℝ (c z - c p) n ≤ 0) ∧
    (∀ z, ¬ Supp c z → inner ℝ (c z - c p) n = 0 → inner ℝ (c z - c p) (perp n) ≤ 0) := by
  classical
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨e, Finset.mem_univ _⟩
  let F : Fin k → P → ℝ := fun p n => Finset.univ.sup' hne fun j => inner ℝ (c j - c p) n
  have hFc : ∀ p, Continuous (F p) := fun p =>
    Continuous.finset_sup'_apply hne fun j _ => by fun_prop
  have hS : IsCompact (Metric.sphere (0 : P) 1) := isCompact_sphere _ _
  have hSn : (Metric.sphere (0 : P) 1).Nonempty :=
    ⟨!₂[1, 0], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]⟩
  choose N hN hNm using fun p => hS.exists_isMinOn hSn (hFc p).continuousOn
  let I : Finset (Fin k) := Finset.univ.filter fun p => ¬ Supp c p
  have hI : ∀ p, p ∈ I ↔ ¬ Supp c p := fun p => by simp [I]
  obtain ⟨p0, hp0, hmin⟩ := I.exists_min_image (fun p => F p (N p)) ⟨e, (hI e).2 he⟩
  set n := N p0 with hn
  have hn1 : ‖n‖ = 1 := by simpa using hN p0
  have hn0 : n ≠ 0 := fun h => by rw [h, norm_zero] at hn1; exact zero_ne_one hn1
  set H := F p0 n with hH
  have hle : ∀ p, ¬ Supp c p → ∀ m : P, ‖m‖ = 1 → ∃ j, H ≤ inner ℝ (c j - c p) m := by
    intro p hp m hm
    have h1 : H ≤ F p m := (hmin p ((hI p).2 hp)).trans (hNm p (by simpa using hm))
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' hne fun j => inner ℝ (c j - c p) m
    exact ⟨j, by rw [← hj]; exact h1⟩
  have hup : ∀ j, inner ℝ (c j - c p0) n ≤ H := fun j =>
    Finset.le_sup' (fun j => inner ℝ (c j - c p0) n) (Finset.mem_univ j)
  have hpos : 0 < H := by
    by_contra h
    exact (hI p0).1 hp0 ⟨n, hn0, fun j => (hup j).trans (not_lt.1 h)⟩
  let R : Finset (Fin k) := I.filter fun p => inner ℝ (c p - c p0) n = 0
  obtain ⟨p, hp, hpm⟩ := R.exists_max_image (fun p => inner ℝ (c p) (perp n))
    ⟨p0, Finset.mem_filter.2 ⟨hp0, by simp⟩⟩
  obtain ⟨hpI, hpr⟩ := Finset.mem_filter.1 hp
  have hsh : ∀ j, inner ℝ (c j - c p) n = inner ℝ (c j - c p0) n := by
    intro j
    have : c j - c p = (c j - c p0) - (c p - c p0) := by abel
    rw [this, inner_sub_left, hpr, sub_zero]
  refine ⟨p, n, H, (hI p).1 hpI, hn1, hpos, fun j => by rw [hsh]; exact hup j,
    hle p ((hI p).1 hpI), fun z hz => ?_, fun z hz hz0 => ?_⟩
  · obtain ⟨j, hj⟩ := hle z hz n hn1
    have h1 := hup j
    rw [← hsh] at h1
    have : c z - c p = (c j - c p) - (c j - c z) := by abel
    rw [this, inner_sub_left]; linarith
  · have := hpm z (Finset.mem_filter.2 ⟨(hI z).2 hz, by rw [← hsh]; exact hz0⟩)
    rw [inner_sub_left]; linarith

/-- The foot of that robot is strictly between two robots of the line. -/
theorem foot_between {p : Fin k} {n e : P} {H : ℝ} (hn : ‖n‖ = 1) (he : ‖e‖ = 1)
    (hne : inner ℝ n e = 0) (hH : 0 < H) (h1 : ∀ j, inner ℝ (c j - c p) n ≤ H)
    (h2 : ∀ m : P, ‖m‖ = 1 → ∃ j, H ≤ inner ℝ (c j - c p) m) :
    ∃ a, inner ℝ (c a - c p) n = H ∧ 0 < inner ℝ (c a - c p) e := by
  by_contra hno
  push Not at hno
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j,
      (inner ℝ (c j - c p) n - H) + ε * inner ℝ (c j - c p) e ≤ 0 := by
    refine Filter.eventually_all.2 fun j => ?_
    rcases lt_or_eq_of_le (h1 j) with h | h
    · exact (ev_neg _ (sub_neg.2 h)).mono fun _ h => h.le
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [h, sub_self, zero_add]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hε) (hno j h)
  obtain ⟨ε, hε, hε0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hε0
  set m := n + ε • e with hm
  have hmm : ‖m‖ ^ 2 = 1 + ε ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hm, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn, he, real_inner_comm n e, hne]
    ring
  have hm1 : 1 < ‖m‖ := by
    by_contra h
    have h3 := norm_nonneg m
    have : ‖m‖ ^ 2 ≤ 1 := by nlinarith
    have := pow_pos hε0 2
    linarith
  have hm0 : 0 < ‖m‖ := one_pos.trans hm1
  obtain ⟨j, hj⟩ := h2 (‖m‖⁻¹ • m) (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hm0.ne'])
  rw [real_inner_smul_right, hm, inner_add_right, real_inner_smul_right, ← hm] at hj
  have h3 := hε j
  have h4 : H * ‖m‖ ≤ inner ℝ (c j - c p) n + ε * inner ℝ (c j - c p) e := by
    rw [← div_eq_inv_mul, le_div_iff₀ hm0] at hj; exact hj
  have h5 : H * 1 < H * ‖m‖ := mul_lt_mul_of_pos_left hm1 hH
  linarith

theorem decomp {n v : P} (hn : ‖n‖ = 1) : v = inner ℝ v n • n + inner ℝ v (perp n) • perp n := by
  have h : n 0 * n 0 + n 1 * n 1 = 1 := by
    rw [← inn, real_inner_self_eq_norm_sq, hn, one_pow]
  apply pext
  · simp only [inn, perp0, perp1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (-(v 0)) * h
  · simp only [inn, perp0, perp1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (-(v 1)) * h

/-- **Some inner robot may go to the boundary**, when all robots of the boundary show `Ext`. -/
theorem dep_exists {l : Fin k → Fin 3} (hE : ∀ i, Supp c i → l i = cE)
    (hI : ∀ i, l i = cO → ¬ Supp c i) {e₀ : Fin k} (he : ¬ Supp c e₀) :
    ∃ i, ¬ Supp c i ∧ ∃ q, Dep (c i) (view c l i) q := by
  obtain ⟨p, n, H, hp, hn, hH, h1, h2, h3, h4⟩ := nearest he
  refine ⟨p, hp, ?_⟩
  set e := perp n with hee
  have hnn : n 0 * n 0 + n 1 * n 1 = 1 := by
    rw [← inn, real_inner_self_eq_norm_sq, hn, one_pow]
  have hen : inner ℝ n e = 0 := by rw [inn, hee, perp0, perp1]; ring
  have hee1 : inner ℝ e e = 1 := by rw [inn, hee, perp0, perp1]; linarith
  have he1 : ‖e‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hee1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg e) two_ne_zero).1 hee1
  have hn2 : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hn0 : n ≠ 0 := fun h => by rw [h, norm_zero] at hn; exact zero_ne_one hn
  obtain ⟨a, ha, ha'⟩ := foot_between hn he1 hen hH h1 h2
  obtain ⟨b, hb, hb'⟩ := foot_between (e := -e) hn (by rw [norm_neg, he1])
    (by rw [inner_neg_right, hen, neg_zero]) hH h1 h2
  rw [inner_neg_right] at hb'
  have hon : ∀ x, inner ℝ (c x - c p) n = H → (c x, cE) ∈ view c l p := by
    intro x hx
    have hs : Supp c x := ⟨n, hn0, fun j => by
      have : c j - c x = (c j - c p) - (c x - c p) := by abel
      rw [this, inner_sub_left, hx]; linarith [h1 j]⟩
    refine mem_view.2 ⟨x, Or.inr ?_, by rw [hE x hs]⟩
    intro w hw1 hw2 hw
    obtain ⟨β, hβ0, hβ1, hβ⟩ :=
      MobilityMatters.Survey.MutualVisibility.Shared.openSegment_sub_common hw
    have hwS : Supp c w := by
      by_contra h
      have := h3 w h
      rw [hβ, real_inner_smul_left, hx] at this
      linarith [mul_pos hβ0 hH]
    obtain ⟨m, hm, hm'⟩ := hwS
    apply hp
    refine ⟨m, hm, fun j => ?_⟩
    have a1 := hm' p
    have a2 := hm' x
    have e1 : c p - c w = (-β) • (c x - c p) := by
      have : c p - c w = -(c w - c p) := by abel
      rw [this, hβ, neg_smul]
    have e2 : c x - c w = (1 - β) • (c x - c p) := by
      have : c x - c w = (c x - c p) - (c w - c p) := by abel
      rw [this, hβ]; module
    rw [e1, real_inner_smul_left] at a1
    rw [e2, real_inner_smul_left] at a2
    have a3 : inner ℝ (c x - c p) m ≤ 0 := by
      by_contra h
      linarith [mul_pos (show 0 < 1 - β by linarith) (not_le.1 h)]
    have a4 := hm' j
    have e3 : c j - c p = (c j - c w) + β • (c x - c p) := by rw [← hβ]; abel
    rw [e3, inner_add_left, real_inner_smul_left]
    linarith [mul_nonpos_of_nonneg_of_nonpos hβ0.le a3]
  have ev1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < inner ℝ (c a - c p) e := by
    filter_upwards [ev_neg 1 (neg_lt_zero.2 ha')] with δ hδ; linarith
  have ev2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, δ ≠ inner ℝ (c j - c p) e := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases h : 0 < inner ℝ (c j - c p) e
    · filter_upwards [ev_neg 1 (neg_lt_zero.2 h)] with δ hδ h5; linarith
    · filter_upwards [self_mem_nhdsWithin] with δ hδ h5
      exact h (h5 ▸ hδ)
  have ev3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z, ¬ Supp c z →
      H * inner ℝ (c z - c p) n + δ * inner ℝ (c z - c p) e ≤ 0 := by
    refine Filter.eventually_all.2 fun z => ?_
    by_cases hz : Supp c z
    · exact Filter.Eventually.of_forall fun _ h => absurd hz h
    rcases lt_or_eq_of_le (h3 z hz) with h | h
    · filter_upwards [ev_neg (inner ℝ (c z - c p) e) (mul_neg_of_pos_of_neg hH h)] with δ hδ _
      exact hδ.le
    · filter_upwards [self_mem_nhdsWithin] with δ hδ _
      rw [h, mul_zero, zero_add]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hδ) (h4 z hz h)
  obtain ⟨δ, ⟨⟨⟨h5, h6⟩, h7⟩, hδ⟩⟩ := (((ev1.and ev2).and ev3).and self_mem_nhdsWithin).exists
  have hδ : 0 < δ := hδ
  set q := c p + (H • n + δ • e) with hq
  have hqp : q - c p = H • n + δ • e := by rw [hq]; abel
  have hqn : inner ℝ (q - c p) n = H := by
    rw [hqp, inner_add_left, real_inner_smul_left, real_inner_smul_left, hn2,
      real_inner_comm n e, hen]; ring
  have hqe : inner ℝ (q - c p) e = δ := by
    rw [hqp, inner_add_left, real_inner_smul_left, real_inner_smul_left, hen, hee1]; ring
  have hz : ∀ z ∈ view c l p, z.2 = cO →
      inner ℝ (z.1 - c p) (q - c p) ≤ 0 ∧ inner ℝ (z.1 - c p) n ≤ 0 := by
    intro z hz hzO
    obtain ⟨j, -, rfl⟩ := mem_view.1 hz
    have hj := hI j hzO
    refine ⟨?_, h3 j hj⟩
    show inner ℝ (c j - c p) (q - c p) ≤ 0
    rw [hqp, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact h7 j hj
  refine ⟨q, c a, c b, n, hon a ha, hon b hb, ?_, ?_, ?_, by rw [hqn]; exact hH, ?_, ?_, hz⟩
  · intro h; rw [h] at ha'; linarith
  · set α := inner ℝ (c a - c p) e with hα
    set β := inner ℝ (c b - c p) e with hβ
    have da := decomp (v := c a - c p) hn
    have db := decomp (v := c b - c p) hn
    rw [ha, ← hee, ← hα] at da
    rw [hb, ← hee, ← hβ] at db
    have h8 : 0 < α - β := by linarith
    refine ⟨(δ - β) / (α - β), (α - δ) / (α - β), div_pos (by linarith) h8,
      div_pos (by linarith) h8, by field_simp; ring, ?_⟩
    have ea : c a = c p + (H • n + α • e) := by rw [← da]; abel
    have eb : c b = c p + (H • n + β • e) := by rw [← db]; abel
    rw [ea, eb, hq]
    apply pext <;>
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp; ring
  · have : c b - c a = (c b - c p) - (c a - c p) := by abel
    rw [this, inner_sub_left, ha, hb, sub_self]
  · intro x hx
    obtain ⟨j, -, rfl⟩ := mem_seen.1 hx
    have : c j - q = (c j - c p) - (q - c p) := by abel
    rw [this, inner_sub_left, hqn]; linarith [h1 j]
  · intro hx
    obtain ⟨j, -, hj⟩ := mem_seen.1 hx
    exact h6 j (by rw [← hj, hqe])

end MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.DepletionProgress
