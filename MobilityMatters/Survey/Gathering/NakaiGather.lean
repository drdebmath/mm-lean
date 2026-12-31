module

public import MobilityMatters.Survey.Gathering.NakaiExit

@[expose] public section

/-!
# Nakai et al.'s Algorithm 4 gathers three robots in every fair event run

`proof/gathering-lights-async.md` §8.  **`nakai_gathers`**: every fair run of the global
abstraction `EventAbs` with the rule `out4` (three robots, three colours S, M, E), from any start with
every robot S and idle, gathers.  A collinear start enters the line phase at once (`start_rec`: `G`,
a clean `C1` or `A0`); otherwise the triangle phase runs until the first collinear time
(`tri_first_line`) and hands over through `exit_line`.  The line phase gathers (`sim_run`,
`line_gathers`).
-/

namespace MobilityMatters.Survey.Gathering.Nakai

open Classical MobilityMatters.Plane MobilityMatters.Survey.Gathering.EventAbs
open MobilityMatters.Assemble.PlaneEvents

set_option linter.unusedSectionVars false

/-- An idle all-S state satisfies the line invariant (one point: `G`; two: a clean `C1`; three:
`A0`). -/
theorem start_rec (s : S1) (hS : ∀ i, s.c i = cS) (hid : ∀ i, s.ph i = .idle) : ∃ r, LInv s r := by
  have hle : (occ1 (cur1 s)).card ≤ 3 := by unfold occ1; exact Finset.card_image_le.trans (by simp)
  have hpos := (occ1_ne (cur1 s)).card_pos
  have hst : ∀ i, Stat s i := fun i => stat_idle (hid i)
  have hpd : ∀ (i : Fin 3) (Q : Fin 3 → ℝ → Prop), PendIs s i Q := fun i _ => pendIs_idle (hid i)
  have hmv : ∀ (i : Fin 3) (Q : ℝ → Prop), MvIn s i Q := fun i _ => mvIn_idle (hid i)
  by_cases h1 : (occ1 (cur1 s)).card = 1
  · refine ⟨.G (s.x 0), fun i => ⟨?_, hmv i _, hpd i _⟩⟩
    exact Finset.card_le_one.1 h1.le _ (mem_occ1 (cur1 s) i) _ (mem_occ1 (cur1 s) 0)
  · by_cases h2 : (occ1 (cur1 s)).card = 2
    · exact ⟨.C1 _ _ false, C1_of_two h2 hS hst (fun i => hpd i _)⟩
    · have h3 : (occ1 (cur1 s)).card = 3 := by omega
      obtain ⟨j, hj1, hj2, hk, hkk⟩ := three_pts h3
      exact ⟨.A0 (lo1 (cur1 s)) (hi1 (cur1 s)), lt_trans hj1 hj2, hS, j, hj1, hj2, hk, hkk, hmv j _,
        hpd j _, fun k _ => ⟨hst k, hpd k _⟩⟩

/-- Two vectors of the plane with zero cross product are parallel. -/
theorem parallel_of_cross {v w : P} (hv : v ≠ 0) (h : cross v w = 0) : ∃ t : ℝ, w = t • v := by
  unfold cross at h
  have hn : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
    intro h0
    apply hv
    have a0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have a1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    ext k; fin_cases k <;> simp [a0, a1]
  refine ⟨(v 0 * w 0 + v 1 * w 1) / (v 0 ^ 2 + v 1 ^ 2), ?_⟩
  ext k
  fin_cases k
  · show w 0 = (v 0 * w 0 + v 1 * w 1) / (v 0 ^ 2 + v 1 ^ 2) * v 0
    rw [div_mul_eq_mul_div, eq_div_iff hn]; linear_combination (-(v 1)) * h
  · show w 1 = (v 0 * w 0 + v 1 * w 1) / (v 0 ^ 2 + v 1 ^ 2) * v 1
    rw [div_mul_eq_mul_div, eq_div_iff hn]; linear_combination (v 0) * h

/-- **A collinear start is on a line**, and its coordinates satisfy the line invariant. -/
theorem start_line {p : Fin 3 → P} (hL : orient (p 0) (p 1) (p 2) = 0) :
    ∃ a u : P, ‖u‖ = 1 ∧ OnL a u ⟨p, fun _ => cS, fun _ => .idle⟩ ∧
      ∃ r, LInv (toS1 a u ⟨p, fun _ => cS, fun _ => .idle⟩) r := by
  have hsr : ∀ a u : P, ∃ r, LInv (toS1 a u ⟨p, fun _ => cS, fun _ => .idle⟩) r :=
    fun a u => start_rec _ (fun _ => rfl) (fun _ => rfl)
  have hlk : ∀ a u : P, ∀ i y, (⟨p, fun _ => cS, fun _ => .idle⟩ : G3).ph i ≠ .moving y :=
    fun _ _ _ _ h => by cases h
  by_cases hall : ∀ i, p i = p 0
  · refine ⟨p 0, EuclideanSpace.single 0 1, by rw [PiLp.norm_single]; simp,
      ⟨fun i => ⟨0, by simp [emb, hall i]⟩, fun i y h => (by cases h), fun i τ b cf h => (by cases h)⟩, hsr _ _⟩
  · push_neg at hall
    obtain ⟨j, hj⟩ := hall
    have hv : p j - p 0 ≠ 0 := sub_ne_zero.2 hj
    obtain ⟨D, hDdef⟩ : ∃ D, ‖p j - p 0‖ = D := ⟨_, rfl⟩
    have hD : 0 < D := by rw [← hDdef]; exact norm_pos_iff.2 hv
    obtain ⟨u, hu'⟩ : ∃ u : P, D⁻¹ • (p j - p 0) = u := ⟨_, rfl⟩
    have hu : ‖u‖ = 1 := by
      rw [← hu', norm_smul, norm_inv, hDdef, Real.norm_eq_abs, abs_of_pos hD, inv_mul_cancel₀ hD.ne']
    have h0j : (0 : Fin 3) ≠ j := by intro e; rw [← e] at hj; exact hj rfl
    have hon : ∀ i, OnLn (p 0) u (p i) := by
      intro i
      have hor : orient (p 0) (p j) (p i) = 0 := by
        by_cases hi0 : i = 0
        · subst hi0; unfold orient cross; simp only [sub_self, PiLp.zero_apply]; ring
        · by_cases hij : i = j
          · subst hij; unfold orient cross; ring
          · have := (onLine_iff_perm (fun k => (p k, cS)) h0j (Ne.symm hij) (Ne.symm hi0)).1 hL
            exact this
      obtain ⟨t, ht⟩ := parallel_of_cross hv hor
      refine ⟨t * D, ?_⟩
      rw [emb, ← hu', smul_smul, mul_assoc, mul_inv_cancel₀ hD.ne', mul_one, ← ht]; abel
    exact ⟨p 0, u, hu, ⟨hon, fun i y h => (by cases h), fun i τ b cf h => (by cases h)⟩, hsr _ _⟩

/-- **Algorithm 4 gathers three robots**: every fair run of the global abstraction from an all-S idle
start gathers. -/
theorem nakai_gathers {g : ℕ → G3} {tr : ℕ → Fin 3 → ℝ} {bit : ℕ → Fin 3 → Bool} {ev : ℕ → Ev 3 P}
    (hR : EventAbs.IsRun out4 g tr bit ev) {p₀ : Fin 3 → P}
    (h0 : g 0 = ⟨p₀, fun _ => cS, fun _ => .idle⟩) : ∃ q T, ∀ t ≥ T, ∀ i, (g t).pos i = q := by
  suffices key : ∃ t₀ a u, ‖u‖ = 1 ∧ OnL a u (g t₀) ∧ ∃ r, LInv (toS1 a u (g t₀)) r by
    obtain ⟨t₀, a, u, hu, hL, r, hr⟩ := key
    obtain ⟨hall, hR1⟩ := sim_run hu hR hL
    obtain ⟨x, T, hx⟩ := line_gathers hR1 (r₀ := r) (by simpa using hr)
    refine ⟨emb a u x, t₀ + T, fun t ht i => ?_⟩
    have h1 := hx (t - t₀) (by omega) i
    have h2 := (hall (t - t₀)).pos i
    rw [show t₀ + (t - t₀) = t by omega] at h1 h2
    rw [← emb_prj hu h2]
    exact congrArg (emb a u) h1
  by_cases hT : OnLine (cur (g 0))
  · refine ⟨0, ?_⟩
    rw [h0]
    rw [h0] at hT
    exact start_line hT
  · let R₀ : Rd := ⟨p₀, ∅, p₀⟩
    have hI0 : TInv (g 0) R₀ := by
      rw [h0]
      have hS : modeOf (fun _ : Fin 3 => cS) = .S := modeOf_S (fun _ => rfl)
      refine ⟨by rw [hS]; exact fun _ => rfl, fun _ => rfl, fun h => absurd hS h, ?_,
        fun i hi => absurd hi (Set.notMem_empty i), fun i _ => rfl, fun i hi => absurd hi (Set.notMem_empty i),
        fun i hi => absurd hi (Set.notMem_empty i), fun i z h => (by cases h), fun i τ b cf h => (by cases h)⟩
      intro hb; apply hT; rw [h0]; exact hb
    obtain ⟨t₁, hL₁, -, hI₁, hab⟩ := tri_first_line hR hI0
    obtain ⟨a, u, hu, hOn, r, hr⟩ := exit_line hI₁ hL₁ hab
    exact ⟨t₁, a, u, hu, hOn, r, hr⟩

end MobilityMatters.Survey.Gathering.Nakai
