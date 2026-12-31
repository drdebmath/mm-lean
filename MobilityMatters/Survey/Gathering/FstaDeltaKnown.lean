module

public import MobilityMatters.Survey.Gathering.TwoFstaLine
public import MobilityMatters.Survey.Gathering.FstaFixedUnit

@[expose] public section

/-!
# Two FSTA robots, non-rigid SSYNC, `δ` known: Algorithm 4 of [Flocchini2016Constant]

Row 46 of `verify/survey/gathering.md` (`obligation_Flocchini2016Constant_two_fsta_0`):
rendezvous of two FSTA robots with three colours, in non-rigid SSYNC, when `δ` is known
([Flocchini2016Constant], Theorem 18, Algorithm 4).  The model reads `δ = 1` in the global unit
(`PlaneUnit.known`), so every scale is `1` and the measured distance is the true one.

The rule `ρF` (colours `A = 0`, `B = 1`, `C = 2`; `d` the distance to the other robot):
* `d = 0`: stay, keep the colour;
* `A`: `d < 1/2` → go to the point at distance `1/2` from the other robot, on the far side,
  colour `A`; `1/2 ≤ d < 1` → go to the other robot, colour `B`; `d ≥ 1` → go to the point
  `1/4` before the midpoint, colour `A`;
* `B`: `1/2 ≤ d < 1` → go to the midpoint, colour `C`; otherwise stay, colour `B`;
* `C`: go to the other robot, colour `C`.

Proof: every round writes the new positions as `xᵢ + μᵢ • (xⱼ - xᵢ)` (`R`, `round_robot`), so
the new distance is `|1 - μ₀ - μ₁| * d` (`D_after`); a non-rigid move with `δ = 1` reaches its
target exactly when the move is shorter than `1`, and otherwise stops after at least `1`
(`stop_frac`, `Frac`).  The phases: `(A, A)` with `d ≥ 1` decreases `d` by `1/4` and keeps
`d ≥ 1/2` (`trans_far`); `(A, A)` with `d < 1/2` goes to `[1/2, 1)` (`trans_near`); `(A, A)` in
`[1/2, 1)` gathers or swaps to `(B, B)` (`trans_mid`); `(B, B)` in `[1/2, 1)` gathers or goes to
`(C, B)` with `d < 1/2` (`trans_BB`); `(C, B)` gathers as soon as the `C` robot is active
(`trans_CB`, fairness).  A gathered configuration never moves again (`gathered_stays`).

Progress log (lane of 11 Nov 2026): rule `ρF`, stopping lemma `stop_frac`, round lemmas
(`round_robot`, `D_after`, `round_pair`), phase transitions (`trans_far`, `trans_near`,
`trans_mid`, `trans_BB`, `trans_CB`), run phases (`phase_*`, `stays_gathered`), convergence
`lineConverges_ρF`, and row 46 `obligation_Flocchini2016Constant_two_fsta_0_discharged`: all
done; `lake env lean` clean (no warnings); `#print axioms` of the row: `propext`,
`Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.Gathering.FstaDeltaKnown

open Classical MobilityMatters MobilityMatters.Common MobilityMatters.Plane
  MobilityMatters.Assemble.Plane MobilityMatters.Formalization
  MobilityMatters.Survey.Gathering.Models MobilityMatters.Survey.Gathering.TwoRobotNormalised
  MobilityMatters.Survey.Gathering.TwoRobotMirror MobilityMatters.Survey.Gathering.TwoFstaLine

/-! ## The rule -/

/-- **Algorithm 4 of [Flocchini2016Constant]** as a line program, `δ = 1`: colours `A = 0`,
`B = 1`, `C = 2`. -/
noncomputable def ρF (d : ℝ) (a : Fin 3) : Fin 3 × ℝ :=
  if d = 0 then (a, 0)
  else if a = 0 then
    (if d < 1 / 2 then (0, 1 - 1 / (2 * d)) else if d < 1 then (1, 1)
      else (0, 1 / 2 - 1 / (4 * d)))
  else if a = 1 then
    (if 1 / 2 ≤ d ∧ d < 1 then (2, 1 / 2) else (1, 0))
  else (2, 1)

theorem ρF_zero (a : Fin 3) : ρF 0 a = (a, 0) := by simp [ρF]

theorem ρF_A_near {d : ℝ} (h0 : 0 < d) (h : d < 1 / 2) : ρF d 0 = (0, 1 - 1 / (2 * d)) := by
  simp only [ρF, h0.ne', h, ↓reduceIte]

theorem ρF_A_mid {d : ℝ} (h1 : 1 / 2 ≤ d) (h2 : d < 1) : ρF d 0 = (1, 1) := by
  have h0 : d ≠ 0 := by intro h; rw [h] at h1; norm_num at h1
  simp only [ρF, h0, not_lt.2 h1, h2, ↓reduceIte]

theorem ρF_A_far {d : ℝ} (h : 1 ≤ d) : ρF d 0 = (0, 1 / 2 - 1 / (4 * d)) := by
  have h0 : d ≠ 0 := by intro h'; rw [h'] at h; norm_num at h
  have h1 : ¬ d < 1 / 2 := by intro h'; linarith
  simp only [ρF, h0, h1, not_lt.2 h, ↓reduceIte]

theorem ρF_B_mid {d : ℝ} (h1 : 1 / 2 ≤ d) (h2 : d < 1) : ρF d 1 = (2, 1 / 2) := by
  have h0 : d ≠ 0 := by intro h; rw [h] at h1; norm_num at h1
  simp only [ρF, h0, h1, h2, and_self, ↓reduceIte, Fin.reduceEq]

theorem ρF_B_out {d : ℝ} (h0 : 0 < d) (h : ¬ (1 / 2 ≤ d ∧ d < 1)) : ρF d 1 = (1, 0) := by
  simp only [ρF, h0.ne', h, ↓reduceIte, Fin.reduceEq]

theorem ρF_C {d : ℝ} (h0 : 0 < d) : ρF d 2 = (2, 1) := by
  simp only [ρF, h0.ne', ↓reduceIte, Fin.reduceEq]

/-! ## The stopping point of a move along the line -/

/-- The fraction `μ` of the vector to the other robot that a robot with the target fraction `λ`
travels, at distance `d`: the whole `λ`, or (when the move is at least `1`) a part of it of
length at least `1`. -/
def Frac (l d μ : ℝ) : Prop :=
  μ = l ∨ (1 ≤ |l| * d ∧ ∃ r, 0 ≤ r ∧ r ≤ 1 ∧ 1 ≤ r * (|l| * d) ∧ μ = r * l)

theorem stop_frac (p q : P) (l τ : ℝ) :
    ∃ μ, stopPoint p (p + l • (q - p)) τ 1 = p + μ • (q - p) ∧ Frac l (dist p q) μ := by
  have hd : dist p (p + l • (q - p)) = |l| * dist p q := by
    rw [dist_eq_norm, show p - (p + l • (q - p)) = -(l • (q - p)) by abel, norm_neg, norm_smul,
      Real.norm_eq_abs, ← dist_eq_norm, dist_comm]
  have hX : 0 ≤ |l| * dist p q := mul_nonneg (abs_nonneg _) dist_nonneg
  unfold stopPoint
  rw [hd]
  split_ifs with h1 h2 h3
  · exact ⟨l, rfl, Or.inl rfl⟩
  · refine ⟨τ * l, by simp [smul_smul], Or.inr ⟨?_, τ, h2.1, (lt_of_not_ge h1).le, h2.2, rfl⟩⟩
    nlinarith [h2.1, h2.2, lt_of_not_ge h1]
  · have hpos : 0 < |l| * dist p q := lt_of_lt_of_le one_pos h3.2
    refine ⟨(1 / (|l| * dist p q)) * l, by simp [smul_smul], Or.inr ⟨h3.2, 1 / (|l| * dist p q),
      by positivity, (div_le_one hpos).2 h3.2, ?_, rfl⟩⟩
    rw [one_div, inv_mul_cancel₀ hpos.ne']
  · exact ⟨l, rfl, Or.inl rfl⟩

theorem frac_exact {l d μ : ℝ} (h : |l| * d < 1) (hf : Frac l d μ) : μ = l := by
  rcases hf with hf | ⟨h1, _⟩
  · exact hf
  · exact absurd h1 (not_le.2 h)

theorem frac_zero {d μ : ℝ} (hf : Frac 0 d μ) : μ = 0 := by
  rcases hf with hf | ⟨_, r, _, _, _, hr⟩
  · exact hf
  · rw [hr, mul_zero]

theorem frac_pos {l d μ : ℝ} (hl : 0 ≤ l) (hf : Frac l d μ) :
    0 ≤ μ ∧ μ ≤ l ∧ (μ = l ∨ 1 ≤ μ * d) := by
  rcases hf with hf | ⟨_, r, hr0, hr1, hr, hμ⟩
  · subst hf; exact ⟨hl, le_rfl, Or.inl rfl⟩
  · rw [abs_of_nonneg hl] at hr
    subst hμ
    refine ⟨mul_nonneg hr0 hl, by nlinarith, Or.inr ?_⟩
    linarith [show r * (l * d) = r * l * d by ring]

/-! ## One round -/

/-- A configuration: positions and colours of the two robots. -/
abbrev Cfg := Fin 2 → P × Fin 3

/-- The distance between the two robots. -/
noncomputable def D (cfg : Cfg) : ℝ := dist (cfg 0).1 (cfg 1).1

theorem oth_oth (k : Fin 2) : oth (oth k) = k := by
  fin_cases k <;> rfl

theorem oth_zero : oth 0 = 1 := rfl

theorem oth_one : oth 1 = 0 := rfl

theorem eq_or_eq_oth (k i : Fin 2) : k = i ∨ k = oth i := by
  fin_cases k <;> fin_cases i <;> simp [oth]

theorem dist_oth (cfg : Cfg) (k : Fin 2) : dist (cfg k).1 (cfg (oth k)).1 = D cfg := by
  fin_cases k
  · rfl
  · exact dist_comm _ _

/-- What a round does to robot `k`: it travels the fraction `μ` of the vector to the other
robot; an inactive robot stays and keeps its colour; an active one travels a fraction allowed
by its rule (`Frac`) and takes the rule's colour. -/
def R (A : Set (Fin 2)) (cfg cfg' : Cfg) (k : Fin 2) (μ : ℝ) : Prop :=
  (cfg' k).1 = (cfg k).1 + μ • ((cfg (oth k)).1 - (cfg k).1) ∧
  (k ∉ A → μ = 0 ∧ (cfg' k).2 = (cfg k).2) ∧
  (k ∈ A → Frac (ρF (D cfg) (cfg k).2).2 (D cfg) μ ∧ (cfg' k).2 = (ρF (D cfg) (cfg k).2).1)

theorem round_robot (A : Set (Fin 2)) (s τ : Fin 2 → ℝ) (hs : ∀ k, s k = 1) (cfg : Cfg)
    (k : Fin 2) : ∃ μ, R A cfg (lineRound (.nonRigid 1) ρF A s τ cfg) k μ := by
  by_cases hk : k ∈ A
  · obtain ⟨μ, hμ, hf⟩ := stop_frac (cfg k).1 (cfg (oth k)).1
      (ρF (D cfg) (cfg k).2).2 (τ k)
    refine ⟨μ, ?_, fun h => absurd hk h, fun _ => ⟨by rwa [dist_oth] at hf, ?_⟩⟩
    · simp only [lineRound, hk, ↓reduceIte, target, moveTo, hs k, one_mul, dist_oth]
      exact hμ
    · simp only [lineRound, hk, ↓reduceIte, hs k, one_mul, dist_oth]
  · refine ⟨0, ?_, fun _ => ⟨rfl, ?_⟩, fun h => absurd h hk⟩
    · simp only [lineRound, hk, ↓reduceIte, zero_smul, add_zero]
    · simp only [lineRound, hk, ↓reduceIte]

/-- **The new distance** is `|1 - μ - ν|` times the old one. -/
theorem D_after {A : Set (Fin 2)} {cfg cfg' : Cfg} {k : Fin 2} {μ ν : ℝ}
    (h1 : R A cfg cfg' k μ) (h2 : R A cfg cfg' (oth k) ν) :
    D cfg' = |1 - μ - ν| * D cfg := by
  have e1 := h1.1
  have e2 := h2.1
  rw [oth_oth] at e2
  rw [← dist_oth cfg' k, ← dist_oth cfg k, e1, e2, dist_eq_norm, dist_eq_norm,
    show (cfg k).1 + μ • ((cfg (oth k)).1 - (cfg k).1) -
      ((cfg (oth k)).1 + ν • ((cfg k).1 - (cfg (oth k)).1)) =
      (1 - μ - ν) • ((cfg k).1 - (cfg (oth k)).1) by module,
    norm_smul, Real.norm_eq_abs]

/-- The two robots of a round, seen from robot `k`. -/
theorem round_pair (A : Set (Fin 2)) (s τ : Fin 2 → ℝ) (hs : ∀ k, s k = 1) (cfg : Cfg)
    (k : Fin 2) : ∃ μ ν, R A cfg (lineRound (.nonRigid 1) ρF A s τ cfg) k μ ∧
      R A cfg (lineRound (.nonRigid 1) ρF A s τ cfg) (oth k) ν ∧
      D (lineRound (.nonRigid 1) ρF A s τ cfg) = |1 - μ - ν| * D cfg := by
  obtain ⟨μ, h1⟩ := round_robot A s τ hs cfg k
  obtain ⟨ν, h2⟩ := round_robot A s τ hs cfg (oth k)
  exact ⟨μ, ν, h1, h2, D_after h1 h2⟩

/-- A gathered configuration does not move. -/
theorem gathered_stays {A : Set (Fin 2)} {cfg cfg' : Cfg} {k : Fin 2} {μ : ℝ}
    (h : R A cfg cfg' k μ) (hD : D cfg = 0) : (cfg' k).1 = (cfg k).1 := by
  have he : (cfg (oth k)).1 = (cfg k).1 := by
    rw [← dist_oth cfg k] at hD
    exact (dist_eq_zero.1 hD).symm
  rw [h.1, he, sub_self, smul_zero, add_zero]

/-! ## The phases, one round at a time -/

section Phases

variable {A : Set (Fin 2)} {cfg cfg' : Cfg} {k : Fin 2} {μ ν : ℝ}

/-- `(A, ·)` far apart: a robot moves at most to `1/4` before the midpoint, and an active one
at least `1/4`. -/
theorem far_robot (h : R A cfg cfg' k μ) (hc : (cfg k).2 = 0) (hd : 1 ≤ D cfg) :
    0 ≤ μ ∧ μ ≤ 1 / 2 - 1 / (4 * D cfg) ∧ (k ∈ A → 1 / 4 ≤ μ * D cfg) ∧ (cfg' k).2 = 0 := by
  have hd0 : 0 < D cfg := by linarith
  have hq : 1 / (4 * D cfg) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hq0 : 0 < 1 / (4 * D cfg) := by positivity
  have hld : (1 / 2 - 1 / (4 * D cfg)) * D cfg = D cfg / 2 - 1 / 4 := by
    field_simp
  by_cases hk : k ∈ A
  · obtain ⟨hf, hcol⟩ := h.2.2 hk
    rw [hc, ρF_A_far hd] at hf hcol
    obtain ⟨h0, h1, h2⟩ := frac_pos (by linarith) hf
    refine ⟨h0, h1, fun _ => ?_, hcol⟩
    rcases h2 with h2 | h2
    · rw [h2, hld]; linarith
    · linarith
  · obtain ⟨h0, hcol⟩ := h.2.1 hk
    exact ⟨h0.ge, by rw [h0]; linarith, fun h' => absurd h' hk, hcol.trans hc⟩

theorem trans_far (h1 : R A cfg cfg' k μ) (h2 : R A cfg cfg' (oth k) ν)
    (hD : D cfg' = |1 - μ - ν| * D cfg) (hA : k ∈ A ∨ oth k ∈ A)
    (hc0 : (cfg k).2 = 0) (hc1 : (cfg (oth k)).2 = 0) (hd : 1 ≤ D cfg) :
    (cfg' k).2 = 0 ∧ (cfg' (oth k)).2 = 0 ∧ 1 / 2 ≤ D cfg' ∧ D cfg' ≤ D cfg - 1 / 4 := by
  obtain ⟨a0, a1, a2, a3⟩ := far_robot h1 hc0 hd
  obtain ⟨b0, b1, b2, b3⟩ := far_robot h2 hc1 hd
  have hd0 : 0 < D cfg := by linarith
  have hq0 : 0 < 1 / (4 * D cfg) := by positivity
  have hld : (1 / 2 - 1 / (4 * D cfg)) * D cfg = D cfg / 2 - 1 / 4 := by
    field_simp
  have hpos : 0 < 1 - μ - ν := by linarith
  rw [abs_of_pos hpos] at hD
  have m1 : μ * D cfg ≤ D cfg / 2 - 1 / 4 := hld ▸ mul_le_mul_of_nonneg_right a1 hd0.le
  have m2 : ν * D cfg ≤ D cfg / 2 - 1 / 4 := hld ▸ mul_le_mul_of_nonneg_right b1 hd0.le
  have m3 : 0 ≤ μ * D cfg := mul_nonneg a0 hd0.le
  have m4 : 0 ≤ ν * D cfg := mul_nonneg b0 hd0.le
  have hexp : D cfg' = D cfg - μ * D cfg - ν * D cfg := by rw [hD]; ring
  refine ⟨a3, b3, by linarith, ?_⟩
  rcases hA with hA | hA
  · linarith [a2 hA]
  · linarith [b2 hA]

/-- `(A, ·)` close: an active robot reaches its target exactly. -/
theorem near_robot (h : R A cfg cfg' k μ) (hc : (cfg k).2 = 0) (hd0 : 0 < D cfg)
    (hd : D cfg < 1 / 2) :
    (cfg' k).2 = 0 ∧ (k ∈ A → μ = 1 - 1 / (2 * D cfg)) ∧ (k ∉ A → μ = 0) := by
  by_cases hk : k ∈ A
  · obtain ⟨hf, hcol⟩ := h.2.2 hk
    rw [hc, ρF_A_near hd0 hd] at hf hcol
    have hinv : 1 < 1 / (2 * D cfg) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    have habs : |1 - 1 / (2 * D cfg)| * D cfg < 1 := by
      rw [abs_of_neg (by linarith)]
      have : -(1 - 1 / (2 * D cfg)) * D cfg = 1 / 2 - D cfg := by field_simp; ring
      rw [this]; linarith
    exact ⟨hcol, fun _ => frac_exact habs hf, fun h' => absurd hk h'⟩
  · obtain ⟨h0, hcol⟩ := h.2.1 hk
    exact ⟨hcol.trans hc, fun h' => absurd h' hk, fun _ => h0⟩

theorem trans_near (h1 : R A cfg cfg' k μ) (h2 : R A cfg cfg' (oth k) ν)
    (hD : D cfg' = |1 - μ - ν| * D cfg) (hA : k ∈ A ∨ oth k ∈ A)
    (hc0 : (cfg k).2 = 0) (hc1 : (cfg (oth k)).2 = 0) (hd0 : 0 < D cfg) (hd : D cfg < 1 / 2) :
    (cfg' k).2 = 0 ∧ (cfg' (oth k)).2 = 0 ∧ 1 / 2 ≤ D cfg' ∧ D cfg' < 1 := by
  obtain ⟨a0, a1, a2⟩ := near_robot h1 hc0 hd0 hd
  obtain ⟨b0, b1, b2⟩ := near_robot h2 hc1 hd0 hd
  refine ⟨a0, b0, ?_⟩
  have hone : (1 - (1 - 1 / (2 * D cfg)) - 0) = 1 / (2 * D cfg) := by ring
  have hone' : |1 / (2 * D cfg)| * D cfg = 1 / 2 := by
    rw [abs_of_pos (by positivity)]; field_simp
  by_cases hk : k ∈ A <;> by_cases ho : oth k ∈ A
  · rw [a1 hk, b1 ho] at hD
    have : 1 - (1 - 1 / (2 * D cfg)) - (1 - 1 / (2 * D cfg)) = (1 - D cfg) / D cfg := by
      field_simp; ring
    rw [this, abs_of_pos (div_pos (by linarith) hd0), div_mul_cancel₀ _ hd0.ne'] at hD
    constructor <;> linarith
  · rw [a1 hk, b2 ho, hone, hone'] at hD
    constructor <;> linarith
  · rw [a2 hk, b1 ho, show 1 - 0 - (1 - 1 / (2 * D cfg)) = 1 / (2 * D cfg) by ring, hone']
      at hD
    constructor <;> linarith
  · exact absurd hA (by tauto)

/-- `(A, ·)` in `[1/2, 1)`: an active robot reaches the other one and takes `B`. -/
theorem mid_robot (h : R A cfg cfg' k μ) (hc : (cfg k).2 = 0) (hd1 : 1 / 2 ≤ D cfg)
    (hd : D cfg < 1) :
    (k ∈ A → μ = 1 ∧ (cfg' k).2 = 1) ∧ (k ∉ A → μ = 0 ∧ (cfg' k).2 = 0) := by
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · obtain ⟨hf, hcol⟩ := h.2.2 hk
    rw [hc, ρF_A_mid hd1 hd] at hf hcol
    exact ⟨frac_exact (by rw [abs_one, one_mul]; exact hd) hf, hcol⟩
  · obtain ⟨h0, hcol⟩ := h.2.1 hk
    exact ⟨h0, hcol.trans hc⟩

theorem trans_mid (h1 : R A cfg cfg' k μ) (h2 : R A cfg cfg' (oth k) ν)
    (hD : D cfg' = |1 - μ - ν| * D cfg) (hA : k ∈ A ∨ oth k ∈ A)
    (hc0 : (cfg k).2 = 0) (hc1 : (cfg (oth k)).2 = 0) (hd1 : 1 / 2 ≤ D cfg) (hd : D cfg < 1) :
    D cfg' = 0 ∨ ((cfg' k).2 = 1 ∧ (cfg' (oth k)).2 = 1 ∧ D cfg' = D cfg) := by
  obtain ⟨a1, a2⟩ := mid_robot h1 hc0 hd1 hd
  obtain ⟨b1, b2⟩ := mid_robot h2 hc1 hd1 hd
  by_cases hk : k ∈ A <;> by_cases ho : oth k ∈ A
  · obtain ⟨e1, c1⟩ := a1 hk
    obtain ⟨e2, c2⟩ := b1 ho
    rw [e1, e2] at hD
    norm_num at hD
    exact Or.inr ⟨c1, c2, hD⟩
  · rw [(a1 hk).1, (b2 ho).1] at hD
    norm_num at hD
    exact Or.inl hD
  · rw [(a2 hk).1, (b1 ho).1] at hD
    norm_num at hD
    exact Or.inl hD
  · exact absurd hA (by tauto)

/-- `(B, ·)` in `[1/2, 1)`: an active robot reaches the midpoint and takes `C`. -/
theorem BB_robot (h : R A cfg cfg' k μ) (hc : (cfg k).2 = 1) (hd1 : 1 / 2 ≤ D cfg)
    (hd : D cfg < 1) :
    (k ∈ A → μ = 1 / 2 ∧ (cfg' k).2 = 2) ∧ (k ∉ A → μ = 0 ∧ (cfg' k).2 = 1) := by
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · obtain ⟨hf, hcol⟩ := h.2.2 hk
    rw [hc, ρF_B_mid hd1 hd] at hf hcol
    refine ⟨frac_exact ?_ hf, hcol⟩
    rw [abs_of_pos (by norm_num)]; linarith
  · obtain ⟨h0, hcol⟩ := h.2.1 hk
    exact ⟨h0, hcol.trans hc⟩

theorem trans_BB (h1 : R A cfg cfg' k μ) (h2 : R A cfg cfg' (oth k) ν)
    (hD : D cfg' = |1 - μ - ν| * D cfg) (hA : k ∈ A ∨ oth k ∈ A)
    (hc0 : (cfg k).2 = 1) (hc1 : (cfg (oth k)).2 = 1) (hd1 : 1 / 2 ≤ D cfg) (hd : D cfg < 1) :
    D cfg' = 0 ∨ ∃ i, (cfg' i).2 = 2 ∧ (cfg' (oth i)).2 = 1 ∧ D cfg' < 1 / 2 := by
  obtain ⟨a1, a2⟩ := BB_robot h1 hc0 hd1 hd
  obtain ⟨b1, b2⟩ := BB_robot h2 hc1 hd1 hd
  by_cases hk : k ∈ A <;> by_cases ho : oth k ∈ A
  · rw [(a1 hk).1, (b1 ho).1] at hD
    norm_num at hD
    exact Or.inl hD
  · rw [(a1 hk).1, (b2 ho).1] at hD
    norm_num at hD
    refine Or.inr ⟨k, (a1 hk).2, (b2 ho).2, ?_⟩
    rw [hD]; linarith
  · rw [(a2 hk).1, (b1 ho).1] at hD
    norm_num at hD
    refine Or.inr ⟨oth k, (b1 ho).2, by rw [oth_oth]; exact (a2 hk).2, ?_⟩
    rw [hD]; linarith
  · exact absurd hA (by tauto)

/-- `(C, B)` close: the `B` robot stays, the `C` robot reaches it as soon as it is active. -/
theorem trans_CB (h1 : R A cfg cfg' k μ) (h2 : R A cfg cfg' (oth k) ν)
    (hD : D cfg' = |1 - μ - ν| * D cfg)
    (hc0 : (cfg k).2 = 2) (hc1 : (cfg (oth k)).2 = 1) (hd0 : 0 < D cfg) (hd : D cfg < 1 / 2) :
    D cfg' = 0 ∨ (k ∉ A ∧ (cfg' k).2 = 2 ∧ (cfg' (oth k)).2 = 1 ∧ D cfg' = D cfg) := by
  have hout : ¬ (1 / 2 ≤ D cfg ∧ D cfg < 1) := fun h => absurd h.1 (not_le.2 hd)
  have hν : ν = 0 ∧ (cfg' (oth k)).2 = 1 := by
    by_cases ho : oth k ∈ A
    · obtain ⟨hf, hcol⟩ := h2.2.2 ho
      rw [hc1, ρF_B_out hd0 hout] at hf hcol
      exact ⟨frac_zero hf, hcol⟩
    · obtain ⟨h0, hcol⟩ := h2.2.1 ho
      exact ⟨h0, hcol.trans hc1⟩
  by_cases hk : k ∈ A
  · obtain ⟨hf, _⟩ := h1.2.2 hk
    rw [hc0, ρF_C hd0] at hf
    have e : μ = 1 := frac_exact (by rw [abs_one, one_mul]; linarith) hf
    rw [e, hν.1] at hD
    norm_num at hD
    exact Or.inl hD
  · obtain ⟨h0, hcol⟩ := h1.2.1 hk
    rw [h0, hν.1] at hD
    norm_num at hD
    exact Or.inr ⟨hk, hcol.trans hc0, hν.2, hD⟩

end Phases

/-! ## Runs -/

theorem active_pair {σ : ℕ → Set (Fin 2)} (hne : ∀ t, (σ t).Nonempty) (t : ℕ) (k : Fin 2) :
    k ∈ σ t ∨ oth k ∈ σ t := by
  obtain ⟨j, hj⟩ := hne t
  rcases eq_or_eq_oth j k with rfl | rfl
  · exact Or.inl hj
  · exact Or.inr hj


section Run

variable {cf : ℕ → Cfg} {σ : ℕ → Set (Fin 2)} {s τ : ℕ → Fin 2 → ℝ}
  (hs : ∀ t i, s t i = 1)
  (hstep : ∀ t, cf (t + 1) = lineRound (.nonRigid 1) ρF (σ t) (s t) (τ t) (cf t))

include hs hstep

theorem run_pair (t : ℕ) (k : Fin 2) :
    ∃ μ ν, R (σ t) (cf t) (cf (t + 1)) k μ ∧ R (σ t) (cf t) (cf (t + 1)) (oth k) ν ∧
      D (cf (t + 1)) = |1 - μ - ν| * D (cf t) := by
  rw [hstep t]
  exact round_pair _ _ _ (hs t) _ k

/-- **Gathered for ever**: from a configuration at distance `0`, nothing moves. -/
theorem stays_gathered {T : ℕ} (h0 : D (cf T) = 0) (n : ℕ) :
    D (cf (T + n)) = 0 ∧ ∀ k, (cf (T + n) k).1 = (cf T k).1 := by
  induction n with
  | zero => exact ⟨h0, fun _ => rfl⟩
  | succ n ih =>
    refine ⟨?_, fun k => ?_⟩
    · obtain ⟨μ, ν, _, _, hD⟩ := run_pair hs hstep (T + n) 0
      rw [show T + (n + 1) = T + n + 1 by omega, hD, ih.1, mul_zero]
    · obtain ⟨μ, _, h1, _, _⟩ := run_pair hs hstep (T + n) k
      rw [show T + (n + 1) = T + n + 1 by omega, gathered_stays h1 ih.1, ih.2 k]

theorem gathers_of_zero {T : ℕ} (h0 : D (cf T) = 0) :
    Survey.Gathering.Gathers (fun t i => (cf t i).1) := by
  have he : (cf T 1).1 = (cf T 0).1 := (dist_eq_zero.1 h0).symm
  refine ⟨T, (cf T 0).1, fun t ht i => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
  show (cf (T + n) i).1 = (cf T 0).1
  rw [(stays_gathered hs hstep h0 n).2 i]
  fin_cases i
  · rfl
  · exact he

/-- `(C, B)` at distance `< 1/2` gathers: the `C` robot is active at some later round. -/
theorem phase_CB (hfair : Schedule.RoundSchedule.Fair σ) (k : Fin 2) (t : ℕ)
    (hc0 : (cf t k).2 = 2) (hc1 : (cf t (oth k)).2 = 1) (hd : D (cf t) < 1 / 2) :
    ∃ T, D (cf T) = 0 := by
  obtain ⟨t', ht', hk⟩ := hfair k t
  have key : ∀ n, t + n ≤ t' → (∃ T, D (cf T) = 0) ∨
      ((cf (t + n) k).2 = 2 ∧ (cf (t + n) (oth k)).2 = 1 ∧ D (cf (t + n)) < 1 / 2) := by
    intro n
    induction n with
    | zero => intro _; exact Or.inr ⟨hc0, hc1, hd⟩
    | succ n ih =>
      intro hn
      rcases ih (by omega) with h | ⟨a, b, c⟩
      · exact Or.inl h
      · rcases (dist_nonneg : 0 ≤ D (cf (t + n))).eq_or_lt with h0 | h0
        · exact Or.inl ⟨_, h0.symm⟩
        · obtain ⟨μ, ν, h1, h2, hD⟩ := run_pair hs hstep (t + n) k
          rcases trans_CB h1 h2 hD a b h0 c with h | ⟨_, a', b', d'⟩
          · exact Or.inl ⟨_, h⟩
          · exact Or.inr ⟨a', b', d' ▸ c⟩
  rcases key (t' - t) (by omega) with h | ⟨a, b, c⟩
  · exact h
  · have ht'' : t + (t' - t) = t' := by omega
    rw [ht''] at a b c
    rcases (dist_nonneg : 0 ≤ D (cf t')).eq_or_lt with h0 | h0
    · exact ⟨_, h0.symm⟩
    · obtain ⟨μ, ν, h1, h2, hD⟩ := run_pair hs hstep t' k
      rcases trans_CB h1 h2 hD a b h0 c with h | ⟨hk', _⟩
      · exact ⟨_, h⟩
      · exact absurd hk hk'

variable (hne : ∀ t, (σ t).Nonempty) (hfair : Schedule.RoundSchedule.Fair σ)

include hne hfair

theorem phase_BB (k : Fin 2) (t : ℕ) (hc0 : (cf t k).2 = 1) (hc1 : (cf t (oth k)).2 = 1)
    (hd1 : 1 / 2 ≤ D (cf t)) (hd : D (cf t) < 1) : ∃ T, D (cf T) = 0 := by
  obtain ⟨μ, ν, h1, h2, hD⟩ := run_pair hs hstep t k
  rcases trans_BB h1 h2 hD (active_pair hne t k) hc0 hc1 hd1 hd with h | ⟨i, a, b, c⟩
  · exact ⟨_, h⟩
  · exact phase_CB hs hstep hfair i (t + 1) a b c

theorem phase_mid (k : Fin 2) (t : ℕ) (hc0 : (cf t k).2 = 0) (hc1 : (cf t (oth k)).2 = 0)
    (hd1 : 1 / 2 ≤ D (cf t)) (hd : D (cf t) < 1) : ∃ T, D (cf T) = 0 := by
  obtain ⟨μ, ν, h1, h2, hD⟩ := run_pair hs hstep t k
  rcases trans_mid h1 h2 hD (active_pair hne t k) hc0 hc1 hd1 hd with h | ⟨a, b, c⟩
  · exact ⟨_, h⟩
  · exact phase_BB hs hstep hne hfair k (t + 1) a b (c ▸ hd1) (c ▸ hd)

theorem phase_near (k : Fin 2) (t : ℕ) (hc0 : (cf t k).2 = 0) (hc1 : (cf t (oth k)).2 = 0)
    (hd0 : 0 < D (cf t)) (hd : D (cf t) < 1 / 2) : ∃ T, D (cf T) = 0 := by
  obtain ⟨μ, ν, h1, h2, hD⟩ := run_pair hs hstep t k
  obtain ⟨a, b, c, d⟩ := trans_near h1 h2 hD (active_pair hne t k) hc0 hc1 hd0 hd
  exact phase_mid hs hstep hne hfair k (t + 1) a b c d

theorem phase_far (k : Fin 2) (n : ℕ) : ∀ t, (cf t k).2 = 0 → (cf t (oth k)).2 = 0 →
    1 / 2 ≤ D (cf t) → D (cf t) ≤ n / 4 → ∃ T, D (cf T) = 0 := by
  induction n with
  | zero =>
    intro t _ _ h1 h2
    norm_num at h2
    linarith
  | succ n ih =>
    intro t hc0 hc1 hd1 hdn
    by_cases hd : D (cf t) < 1
    · exact phase_mid hs hstep hne hfair k t hc0 hc1 hd1 hd
    · obtain ⟨μ, ν, h1, h2, hD⟩ := run_pair hs hstep t k
      obtain ⟨a, b, c, d⟩ := trans_far h1 h2 hD (active_pair hne t k) hc0 hc1 (not_lt.1 hd)
      refine ih (t + 1) a b c ?_
      push_cast at hdn
      linarith

end Run

/-! ## The row -/

/-- **Algorithm 4 of [Flocchini2016Constant] gathers** every run of the analytic rounds, from
colour `A`, under any fair SSYNC schedule with the global unit (`δ = 1` known). -/
theorem lineConverges_ρF : LineConverges (.nonRigid 1) .known ρF 0 := by
  intro cf σ s τ h0 hne hfair hu _ hstep
  have hs : ∀ t i, s t i = 1 := hu
  have hG : ∃ T, D (cf T) = 0 := by
    have hc0 : (cf 0 0).2 = 0 := h0 0
    have hc1 : (cf 0 (oth 0)).2 = 0 := h0 _
    rcases (dist_nonneg : 0 ≤ D (cf 0)).eq_or_lt with hd | hd
    · exact ⟨0, hd.symm⟩
    · by_cases hn : D (cf 0) < 1 / 2
      · exact phase_near hs hstep hne hfair 0 0 hc0 hc1 hd hn
      · exact phase_far hs hstep hne hfair 0 ⌈4 * D (cf 0)⌉₊ 0 hc0 hc1 (not_lt.1 hn)
          (by have := Nat.le_ceil (4 * D (cf 0)); linarith)
  obtain ⟨T, hT⟩ := hG
  exact gathers_of_zero hs hstep hT

/-- **Row 46** (`obligation_Flocchini2016Constant_two_fsta_0`): two FSTA robots, non-rigid SSYNC,
`δ` known, rendezvous with three colours ([Flocchini2016Constant], Theorem 18). -/
theorem obligation_Flocchini2016Constant_two_fsta_0_discharged :
    Claims.gathering.obligation_Flocchini2016Constant_two_fsta_0 model_two_fsta
      model_two_fsta_assumptions :=
  TwoFstaLine.claimT_of_line goal_two_fsta rfl rfl lineConverges_ρF (le_refl 3)

/-- **Row `obligation_optimal_colours_two_fsta`**: the colour complexity is exactly three (row 46
above, and Theorem 1 of [Otaka2026TwoState] in the model with `δ` known, row 47:
`TwoRobotMirror.obligation_lb_Otaka2026TwoState_two_fsta_0_discharged`). -/
theorem obligation_optimal_colours_two_fsta_discharged :
    Claims.gathering.obligation_optimal_colours_two_fsta model_two_fsta
      model_two_fsta_assumptions :=
  TeamClass.colourComplexityIsT_of_claim_question (q := 2)
    obligation_Flocchini2016Constant_two_fsta_0_discharged
    TwoRobotMirror.obligation_lb_Otaka2026TwoState_two_fsta_0_discharged

/-- **The lower bound of row 47 is not vacuous**: a uniform program with three colours meets the
goal on every instance (row 46), and a uniform one-colour program covers a start of two
distinct points. -/
theorem two_fsta_nonvacuousT :
    ClaimT model_two_fsta .finite (Bound.atMost (fun _ => 3)) .finite .finite ∧
    ∃ (v : model_two_fsta.Algo) (w : model_two_fsta.World),
      Covers model_two_fsta .finite 0 v w ∧ model_two_fsta.coloursAt v w = 1 ∧
        Function.Injective w.1.2.start := by
  refine ⟨obligation_Flocchini2016Constant_two_fsta_0_discharged, ?_⟩
  obtain ⟨alg, w, hw, hc, hinj⟩ :=
    FstaFixedUnit.small_admittedU (mem := .fsta) (mv := .nonRigid 1) (sch := .ssync) (u := .known)
      goal_two_fsta rfl rfl (by decide)
  obtain ⟨v, hv, hcv⟩ := TeamClass.assembleT_coloursAt_of_old _ _ alg w hw
  exact ⟨v, w, hv, hcv.trans hc, hinj⟩

end MobilityMatters.Survey.Gathering.FstaDeltaKnown
