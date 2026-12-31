module

public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventCore
public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventLineCycleLiveN
public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventLineCycleLiveG
public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventLineCycleLiveE

@[expose] public section

/-!
# Prove one clean midpoint cycle decreases the diameter

| Source | Lean name | Status |
| --- | --- | --- |
| Nakai et al. (2021), Algorithm 5, pp. 23–24; Lemma 16, pp. 25–28 | `event_line_cycle` | PROVED (CONDITIONAL: on the sibling stubs `cyc_init`, `cyc_liveN`, `cyc_liveG`, `cyc_liveE` and their prerequisites, hub tasks #2022–#2027) |
| (helper) all-E end of the M-to-E phase | `cyc_final` | PROVED |

From `CleanTwoS` on the points `A ≠ B` the run starts in the S-to-M phase `CyN` (`cyc_init`).
That phase ends (`cyc_liveN`) either by gathering at an endpoint `X` (`CyG X`), which completes
with all robots at rest on `X` (`cyc_liveG`), or by the M-to-E phase `CyE`, which reaches a state
where every robot is E (`cyc_liveE`). There every robot is E, stationary and in the core
`segment (cyK1 A B) (cyK2 A B)`, whose length is `(1 - 2 * cyFrac A B) * dist A B`, that is
`0` if `dist A B ≤ 2` and `dist A B - 2` otherwise; so the natural ceiling of the diameter drops
strictly (`cyc_final`).
-/

namespace MobilityMatters.Survey.Gathering.NakaiN

open Classical MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Gathering.Models
open Nakai (cS cM cE)

/-- Points of one segment are collinear (copy of `elg_col_seg`, `EventLineGather.lean`). -/
theorem cyc_col_seg {A B : P} {F : Finset P} (h : ∀ z ∈ F, z ∈ segment ℝ A B) : Col F := by
  intro a ha b hb c hc
  obtain ⟨a1, a2, -, -, ha12, rfl⟩ := h a ha
  obtain ⟨b1, b2, -, -, hb12, rfl⟩ := h b hb
  obtain ⟨c1, c2, -, -, hc12, rfl⟩ := h c hc
  obtain rfl : a1 = 1 - a2 := by linarith
  obtain rfl : b1 = 1 - b2 := by linarith
  obtain rfl : c1 = 1 - c2 := by linarith
  unfold Nakai.orient Nakai.cross
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Two points of a segment are at most its length apart. -/
theorem cyc_seg_dist {a b x y : P} (hx : x ∈ segment ℝ a b) (hy : y ∈ segment ℝ a b) :
    dist x y ≤ dist a b := by
  have hs := dist_add_dist_of_mem_segment hx
  have hxa : dist a x ≤ dist a b := by linarith [dist_nonneg (x := x) (y := b)]
  have hxb : dist x b ≤ dist a b := by linarith [dist_nonneg (x := a) (y := x)]
  have ha : a ∈ Metric.closedBall x (dist a b) := Metric.mem_closedBall.2 hxa
  have hb : b ∈ Metric.closedBall x (dist a b) :=
    Metric.mem_closedBall.2 (by rw [dist_comm]; exact hxb)
  have hy' := (convex_closedBall x (dist a b)).segment_subset ha hb hy
  rw [dist_comm]
  exact Metric.mem_closedBall.1 hy'

/-- The length of the core. -/
theorem cyc_core_dist {A B : P} :
    dist (cyK1 A B) (cyK2 A B) = (1 - 2 * cyFrac A B) * dist A B := by
  have hc : cyFrac A B ≤ (2 : ℝ)⁻¹ := min_le_right _ _
  have hv : cyK1 A B - cyK2 A B = (1 - 2 * cyFrac A B) • (A - B) := by
    simp only [cyK1, cyK2]
    module
  rw [dist_eq_norm, hv, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith),
    ← dist_eq_norm]

/-- The natural ceiling of the core length is below that of the initial distance. -/
theorem cyc_ceil {A B : P} (hAB : A ≠ B) :
    ⌈(1 - 2 * cyFrac A B) * dist A B⌉₊ < ⌈dist A B⌉₊ := by
  have hd : 0 < dist A B := dist_pos.2 hAB
  by_cases h2 : dist A B ≤ 2
  · have hc : cyFrac A B = (2 : ℝ)⁻¹ := by
      unfold cyFrac
      apply min_eq_right
      rw [inv_le_inv₀ (by norm_num) hd]
      exact h2
    rw [hc, show (1 - 2 * (2 : ℝ)⁻¹) * dist A B = 0 by ring, Nat.ceil_zero]
    exact Nat.ceil_pos.2 hd
  · have h2' : 2 < dist A B := not_le.1 h2
    have hc : cyFrac A B = (dist A B)⁻¹ := by
      unfold cyFrac
      apply min_eq_left
      exact ((inv_lt_inv₀ hd (by norm_num)).2 h2').le
    have hinv : dist A B * (dist A B)⁻¹ = 1 := mul_inv_cancel₀ hd.ne'
    have he : (1 - 2 * cyFrac A B) * dist A B = dist A B - 2 := by
      rw [hc]
      linear_combination (-2 : ℝ) * hinv
    rw [he]
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ dist A B - 2 by linarith)
    have h3 := Nat.le_ceil (dist A B)
    have h4 : (⌈dist A B - 2⌉₊ : ℝ) < ⌈dist A B⌉₊ := by linarith
    exact_mod_cast h4

/-- At an all-E state of the M-to-E phase the configuration is a settled all-E line whose
diameter ceiling is below the initial one. -/
theorem cyc_final {n : ℕ} {A B : P} (hAB : A ≠ B) {g : NState n}
    (hC : ∀ i, CyC A B g i) (hE : CyE A B g) (hall : ∀ i, g.lt i = cE) :
    CleanE g ∧ diameterBudget g < ⌈dist A B⌉₊ := by
  have hclean : CleanE g := by
    refine And.intro ?_ ?_
    · apply cyc_col_seg (A := A) (B := B)
      intro z hz
      simp only [eventPoints, Finset.mem_image, Finset.mem_univ, true_and] at hz
      obtain ⟨i, rfl⟩ := hz
      exact (hC i).seg
    · intro i
      exact ⟨hall i, (hC i).eStat (hall i), fun τ cf r h => (hC i).eLook (hall i) τ cf r h⟩
  refine ⟨hclean, lt_of_le_of_lt ?_ (cyc_ceil hAB)⟩
  rw [← cyc_core_dist]
  unfold diameterBudget
  apply Finset.sup_le
  intro i _
  show (Finset.univ.sup fun j => ⌈dist (g.pos i) (g.pos j)⌉₊) ≤ _
  apply Finset.sup_le
  intro j _
  exact Nat.ceil_mono (cyc_seg_dist (hE.eCore i (hall i)) (hE.eCore j (hall j)))

theorem event_line_cycle {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P}
    (hr : NRun g tr out ev) (hn : 3 ≤ n) (T : ℕ) (hS : CleanTwoS (g T)) :
    ∃ U ≥ T, GatheredAtRest (g U) ∨
      (CleanE (g U) ∧ diameterBudget (g U) < diameterBudget (g T)) := by
  have hS' := hS
  obtain ⟨hcard, -⟩ := hS'
  obtain ⟨A, B, hAB, hpts⟩ := Finset.card_eq_two.1 hcard
  obtain ⟨hC0, hN0⟩ := cyc_init hAB (g T) hpts hS
  have hbT : ⌈dist A B⌉₊ ≤ diameterBudget (g T) := by
    have hA : A ∈ eventPoints (g T) := by rw [hpts]; simp
    have hB : B ∈ eventPoints (g T) := by rw [hpts]; simp
    simp only [eventPoints, Finset.mem_image, Finset.mem_univ, true_and] at hA hB
    obtain ⟨i, hi⟩ := hA
    obtain ⟨j, hj⟩ := hB
    unfold diameterBudget
    have h1 := Finset.le_sup (f := fun j => ⌈dist ((g T).pos i) ((g T).pos j)⌉₊)
      (Finset.mem_univ j)
    have h2 := Finset.le_sup
      (f := fun i => Finset.univ.sup fun j => ⌈dist ((g T).pos i) ((g T).pos j)⌉₊)
      (Finset.mem_univ i)
    simp only [hi, hj] at h1 h2
    exact le_trans h1 h2
  obtain ⟨t1, ht1, hC1, hmode⟩ := cyc_liveN hr hn hAB T hC0 hN0
  rcases hmode with hG | hG | hE
  · obtain ⟨U, hU, hgat⟩ := cyc_liveG hr hn hAB t1 hC1 hG
    exact ⟨U, by omega, Or.inl hgat⟩
  · obtain ⟨U, hU, hgat⟩ := cyc_liveG hr hn hAB t1 hC1 hG
    exact ⟨U, by omega, Or.inl hgat⟩
  · obtain ⟨U, hU, hCU, hEU, hall⟩ := cyc_liveE hr hn hAB t1 hC1 hE
    obtain ⟨hclean, hlt⟩ := cyc_final hAB hCU hEU hall
    exact ⟨U, by omega, Or.inr ⟨hclean, lt_of_lt_of_le hlt hbT⟩⟩

end MobilityMatters.Survey.Gathering.NakaiN
