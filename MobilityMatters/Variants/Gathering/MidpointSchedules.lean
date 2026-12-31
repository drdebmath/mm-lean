module

public import MobilityMatters.Variants.Gathering.TwoSsync

@[expose] public section

/-!
# Midpoint motion under arbitrary SSYNC schedules

Elementary derivations for the operational `Theorems.run` of `TwoSsync.midpointAlgo`:
two deterministic oblivious point robots, rigid moves, a common unit, and fixed linear
isometry frames. Empty rounds are allowed in the algebra; the convergence results assume
nonempty rounds (hence apply to SSYNC). These statements do not establish a solution in
the generated non-rigid survey model.

Source context: Flocchini–Santoro–Viglietta–Yamashita, local
`Flocchini2016Constant.pdf` = arXiv:1306.1956v1, 8 June 2013, §1.1, pp. 1–2.
That section recalls the FSYNC/SSYNC distinction. The calculations here are elementary
derivations, not named results attributed to that paper or claims of mathematical novelty.

| Derivation | Lean names | Status |
|---|---|---|
| Activation classification and factor bounds | `activity_cases`, `roundFactor_*` | PROVED |
| Operational one-round gap and finite product | `midpoint_gap_step`, `midpoint_gap_product` | PROVED |
| Singleton counting and exact gap | `singletonCount_*`, `gapProduct_without_both`, `midpoint_gap_singletons` | PROVED |
| Exact criterion for finite gathering | `midpoint_gathers_iff_prior_both`, `midpoint_gathers_iff_exists_both` | PROVED |
| Permanence after any gathering time | `midpoint_positions_fixed_of_gathered` | PROVED |
| Distance contraction and convergence | `midpoint_gap_norm_product`, `midpoint_gap_norm_antitone`, `midpoint_gap_norm_bound`, `midpoint_gap_tendsto_zero` | PROVED |
| Operational invariances | `midpoint_run_prefix_congr`, `midpoint_run_frames_congr`, `midpoint_translation_covariant`, `midpoint_gap_same_activity_profile` | PROVED |

## Survey linkage (artifact audit, hub task 334, 22 Nov 2026)

Classification: **(c) results in their own model**, together with the only user of this file,
`Variants/Gathering/MidpointLimits.lean`: no generated row uses either module. Context record
`gathering/two-ssync/lower_bound/Flocchini2016Constant`
(`Claims.gathering.obligation_lb_Flocchini2016Constant_two_ssync_0`, discharged in
`Variants/Gathering/TwoSsync.lean` and `Survey/Gathering/Proofs.lean` without this file). Unreachable
from the library roots (listed in `scripts/unreachable_allowlist.txt`).
-/

namespace MobilityMatters.Variants.Gathering.MidpointSchedules
open MobilityMatters.Schedule Classical
open MobilityMatters.Variants.Gathering.TwoSsync

/-- A round activates both robots. -/
def bothActive (σ : RoundSchedule (Fin 2)) (t : ℕ) : Prop := σ t = Set.univ
/-- A round activates exactly one robot. -/
def oneActive (σ : RoundSchedule (Fin 2)) (t : ℕ) : Prop := σ t = {0} ∨ σ t = {1}
/-- Count singleton activations before time `t`. -/
noncomputable def singletonCount (σ : RoundSchedule (Fin 2)) : ℕ → ℕ
  | 0 => 0
  | t + 1 => singletonCount σ t + if oneActive σ t then 1 else 0
/-- Gap factor for one round, including the empty-round extension. -/
noncomputable def roundFactor (act : Set (Fin 2)) : ℝ :=
  if act = Set.univ then 0 else if act.Nonempty then 1 / 2 else 1
/-- Product of the gap factors in a finite schedule prefix. -/
noncomputable def gapProduct (σ : RoundSchedule (Fin 2)) (t : ℕ) : ℝ :=
  ∏ j ∈ Finset.range t, roundFactor (σ j)

/-- The four possible activation sets of two robots. -/
theorem activity_cases (act : Set (Fin 2)) :
    act = ∅ ∨ act = {0} ∨ act = {1} ∨ act = Set.univ := by
  by_cases h0 : (0 : Fin 2) ∈ act <;> by_cases h1 : (1 : Fin 2) ∈ act
  · right; right; right; ext i; fin_cases i <;> simp_all
  · right; left; ext i; fin_cases i <;> simp_all
  · right; right; left; ext i; fin_cases i <;> simp_all
  · left; ext i; fin_cases i <;> simp_all

/-- Every round factor is nonnegative. -/
theorem roundFactor_nonneg (act : Set (Fin 2)) : 0 ≤ roundFactor act := by
  unfold roundFactor; split_ifs <;> norm_num

/-- Empty rounds cannot increase the gap factor beyond one. -/
theorem roundFactor_le_one (act : Set (Fin 2)) : roundFactor act ≤ 1 := by
  unfold roundFactor; split_ifs <;> norm_num

/-- Every nonempty round contracts by at least a factor of one half. -/
theorem roundFactor_le_half (act : Set (Fin 2)) (h : act.Nonempty) :
    roundFactor act ≤ 1 / 2 := by
  unfold roundFactor; split_ifs <;> norm_num at *

/-- A non-simultaneous round has the singleton-count factor. -/
theorem roundFactor_without_both (σ : RoundSchedule (Fin 2)) (t : ℕ)
    (h : σ t ≠ Set.univ) :
    roundFactor (σ t) = (1 / 2 : ℝ) ^ (if oneActive σ t then 1 else 0) := by
  rcases activity_cases (σ t) with he | he | he | he
  · have hn : (∅ : Set (Fin 2)) ≠ Set.univ := by
      intro hh; have := Set.ext_iff.mp hh (0 : Fin 2); simp at this
    simp [roundFactor, oneActive, he, hn]
  · have hn : ({0} : Set (Fin 2)) ≠ Set.univ := by
      intro hh; have := Set.ext_iff.mp hh (1 : Fin 2); simp at this
    simp [roundFactor, oneActive, he, hn]
  · have hn : ({1} : Set (Fin 2)) ≠ Set.univ := by
      intro hh; have := Set.ext_iff.mp hh (0 : Fin 2); simp at this
    simp [roundFactor, oneActive, he, hn]
  · exact (h he).elim

/-- The gap is unchanged, halved, or zeroed according to the round activation set. -/
theorem midpoint_gap_step (L : Theorems.Frames) (act : Set (Fin 2))
    (c : Fin 2 → Theorems.P) :
    Theorems.gap (Theorems.step midpointAlgo L act c) =
      roundFactor act • Theorems.gap c := by
  unfold Theorems.gap
  rw [midpoint_step_position, midpoint_step_position]
  by_cases h0 : (0 : Fin 2) ∈ act <;> by_cases h1 : (1 : Fin 2) ∈ act
  · have hu : act = Set.univ := by ext i; fin_cases i <;> simp_all
    simp only [hu, roundFactor, zero_smul, Set.mem_univ, ↓reduceIte,
      TwoSsync.midpoint, Theorems.other]
    norm_num
    module
  · have hb : act ≠ Set.univ := by intro hh; simp [hh] at h1
    have hn : act.Nonempty := ⟨0, h0⟩
    simp only [h0, h1, ↓reduceIte, roundFactor, hb, hn, TwoSsync.midpoint,
      Theorems.other]
    norm_num
    module
  · have hb : act ≠ Set.univ := by intro hh; simp [hh] at h0
    have hn : act.Nonempty := ⟨1, h1⟩
    simp only [h0, h1, ↓reduceIte, roundFactor, hb, hn, TwoSsync.midpoint,
      Theorems.other]
    norm_num
    module
  · have hn : ¬act.Nonempty := by
      rintro ⟨i, hi⟩; fin_cases i <;> contradiction
    have hb : act ≠ Set.univ := by intro hh; simp [hh] at h0
    simp [h0, h1, roundFactor, hb, hn]

/-- Exact operational gap after every finite prefix, with arbitrary empty rounds. -/
theorem midpoint_gap_product (L : Theorems.Frames) (σ : RoundSchedule (Fin 2))
    (c₀ : Fin 2 → Theorems.P) (t : ℕ) :
    Theorems.gap (Theorems.run midpointAlgo L σ c₀ t) =
      gapProduct σ t • Theorems.gap c₀ := by
  induction t with
  | zero => simp [Theorems.run, gapProduct]
  | succ t ih =>
      rw [Theorems.run, midpoint_gap_step, ih, smul_smul]
      simp only [gapProduct, Finset.prod_range_succ]
      rw [mul_comm]

/-- Singleton count never exceeds the number of elapsed rounds. -/
theorem singletonCount_le (σ : RoundSchedule (Fin 2)) (t : ℕ) :
    singletonCount σ t ≤ t := by
  induction t with
  | zero => simp [singletonCount]
  | succ t ih => unfold singletonCount; split_ifs <;> omega

/-- With no empty or simultaneous rounds, every elapsed round is counted once. -/
theorem singletonCount_eq_time (σ : RoundSchedule (Fin 2)) (t : ℕ)
    (hn : ∀ j < t, (σ j).Nonempty) (hb : ∀ j < t, σ j ≠ Set.univ) :
    singletonCount σ t = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have hs : oneActive σ t := by
        rcases activity_cases (σ t) with he | he | he | he
        · have h := hn t (by omega); simp [he] at h
        · exact Or.inl he
        · exact Or.inr he
        · exact (hb t (by omega) he).elim
      rw [singletonCount, ih (by intro j hj; exact hn j (by omega))
        (by intro j hj; exact hb j (by omega))]
      simp [hs]

/-- Singleton count depends only on the singleton-activity profile of the prefix. -/
theorem singletonCount_congr (σ τ : RoundSchedule (Fin 2)) (t : ℕ)
    (h : ∀ j < t, oneActive σ j ↔ oneActive τ j) :
    singletonCount σ t = singletonCount τ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [singletonCount, singletonCount, ih (by intro j hj; exact h j (by omega))]
      simp [h t (by omega)]

/-- In a prefix without simultaneous activation, every singleton contributes one half. -/
theorem gapProduct_without_both (σ : RoundSchedule (Fin 2)) (t : ℕ)
    (h : ∀ j < t, σ j ≠ Set.univ) :
    gapProduct σ t = (1 / 2 : ℝ) ^ singletonCount σ t := by
  induction t with
  | zero => simp [gapProduct, singletonCount]
  | succ t ih =>
      rw [gapProduct, Finset.prod_range_succ]
      change gapProduct σ t * roundFactor (σ t) = _
      rw [ih (by intro j hj; exact h j (by omega)),
        roundFactor_without_both σ t (h t (by omega)), ← pow_add]
      rfl

/-- Exact gap before any simultaneous activation, including prefixes with idle rounds. -/
theorem midpoint_gap_singletons (L : Theorems.Frames) (σ : RoundSchedule (Fin 2))
    (c₀ : Fin 2 → Theorems.P) (t : ℕ) (h : ∀ j < t, σ j ≠ Set.univ) :
    Theorems.gap (Theorems.run midpointAlgo L σ c₀ t) =
      (1 / 2 : ℝ) ^ singletonCount σ t • Theorems.gap c₀ := by
  rw [midpoint_gap_product, gapProduct_without_both σ t h]

/-- Every gathered operational configuration remains at the same positions forever. -/
theorem midpoint_positions_fixed_of_gathered (L : Theorems.Frames)
    (σ : RoundSchedule (Fin 2)) (c₀ : Fin 2 → Theorems.P) (t u : ℕ)
    (h : Theorems.run midpointAlgo L σ c₀ t 0 =
      Theorems.run midpointAlgo L σ c₀ t 1) (i : Fin 2) :
    Theorems.run midpointAlgo L σ c₀ (t + u) i =
      Theorems.run midpointAlgo L σ c₀ t i := by
  induction u generalizing i with
  | zero => simp
  | succ u ih =>
      rw [show t + (u + 1) = (t + u) + 1 by omega, Theorems.run]
      have hg : Theorems.run midpointAlgo L σ c₀ (t + u) 0 =
          Theorems.run midpointAlgo L σ c₀ (t + u) 1 := by rw [ih 0, ih 1, h]
      exact (midpoint_stays L _ _ hg i).trans (ih i)

/-- From distinct positions, gathering by time `t` is equivalent to a prior both-active round. -/
theorem midpoint_gathers_iff_prior_both (L : Theorems.Frames)
    (σ : RoundSchedule (Fin 2)) (c₀ : Fin 2 → Theorems.P)
    (h₀ : c₀ 0 ≠ c₀ 1) (t : ℕ) :
    (Theorems.run midpointAlgo L σ c₀ t 0 = Theorems.run midpointAlgo L σ c₀ t 1) ↔
      ∃ j < t, bothActive σ j := by
  constructor
  · intro hg
    by_contra hn
    have hno : ∀ j < t, σ j ≠ Set.univ := by
      intro j hj hb; exact hn ⟨j, hj, hb⟩
    have hgap := midpoint_gap_singletons L σ c₀ t hno
    have hz : Theorems.gap (Theorems.run midpointAlgo L σ c₀ t) = 0 := by
      simp [Theorems.gap, hg]
    rw [hgap] at hz
    rcases smul_eq_zero.mp hz with hs | hs
    · exact (pow_ne_zero _ (by norm_num : (1 / 2 : ℝ) ≠ 0)) hs
    · exact h₀ (sub_eq_zero.mp hs).symm
  · rintro ⟨j, hj, hb⟩
    have hg : Theorems.run midpointAlgo L σ c₀ (j + 1) 0 =
        Theorems.run midpointAlgo L σ c₀ (j + 1) 1 := by
      change Theorems.step midpointAlgo L (σ j) _ 0 =
        Theorems.step midpointAlgo L (σ j) _ 1
      rw [hb]; exact midpoint_fsync_first_round L _
    have ht : j + 1 + (t - (j + 1)) = t := by omega
    have h0 := midpoint_positions_fixed_of_gathered L σ c₀ (j+1) (t-(j+1)) hg 0
    have h1 := midpoint_positions_fixed_of_gathered L σ c₀ (j+1) (t-(j+1)) hg 1
    simpa [ht] using h0.trans (hg.trans h1.symm)

/-- Global finite-time gathering criterion for an arbitrary schedule. -/
theorem midpoint_gathers_iff_exists_both (L : Theorems.Frames)
    (σ : RoundSchedule (Fin 2)) (c₀ : Fin 2 → Theorems.P) (h₀ : c₀ 0 ≠ c₀ 1) :
    Theorems.Gathers midpointAlgo L σ c₀ ↔ ∃ j, bothActive σ j := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨j, _, hj⟩ := (midpoint_gathers_iff_prior_both L σ c₀ h₀ t).mp ht
    exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨j+1, (midpoint_gathers_iff_prior_both L σ c₀ h₀ (j+1)).mpr
      ⟨j, by omega, hj⟩⟩

/-- Products of gap factors are nonnegative. -/
theorem gapProduct_nonneg (σ : RoundSchedule (Fin 2)) (t : ℕ) :
    0 ≤ gapProduct σ t := by
  exact Finset.prod_nonneg (by intro j hj; exact roundFactor_nonneg _)

/-- The product vanishes precisely when the prefix contains simultaneous activation. -/
theorem gapProduct_zero_iff (σ : RoundSchedule (Fin 2)) (t : ℕ) :
    gapProduct σ t = 0 ↔ ∃ j < t, bothActive σ j := by
  constructor
  · intro hz
    by_contra hn
    have hno : ∀ j < t, σ j ≠ Set.univ := by
      intro j hj hb; exact hn ⟨j, hj, hb⟩
    rw [gapProduct_without_both σ t hno] at hz
    exact (pow_ne_zero _ (by norm_num : (1/2 : ℝ) ≠ 0)) hz
  · rintro ⟨j, hj, hb⟩
    apply Finset.prod_eq_zero (Finset.mem_range.mpr hj)
    rw [show σ j = Set.univ from hb]
    simp [roundFactor]

/-- Exact distance as the nonnegative product times the initial distance. -/
theorem midpoint_gap_norm_product (L : Theorems.Frames) (σ : RoundSchedule (Fin 2))
    (c₀ : Fin 2 → Theorems.P) (t : ℕ) :
    ‖Theorems.gap (Theorems.run midpointAlgo L σ c₀ t)‖ =
      gapProduct σ t * ‖Theorems.gap c₀‖ := by
  rw [midpoint_gap_product, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (gapProduct_nonneg σ t)]

/-- Distance never increases, even if some rounds are empty. -/
theorem midpoint_gap_norm_antitone (L : Theorems.Frames) (σ : RoundSchedule (Fin 2))
    (c₀ : Fin 2 → Theorems.P) :
    Antitone (fun t => ‖Theorems.gap (Theorems.run midpointAlgo L σ c₀ t)‖) := by
  apply antitone_nat_of_succ_le
  intro t
  rw [Theorems.run, midpoint_gap_step, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (roundFactor_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (roundFactor_le_one _)

/-- Every nonempty round gives at least one halving of the distance. -/
theorem midpoint_gap_norm_bound (L : Theorems.Frames) (σ : RoundSchedule (Fin 2))
    (hσ : ∀ t, (σ t).Nonempty) (c₀ : Fin 2 → Theorems.P) (t : ℕ) :
    ‖Theorems.gap (Theorems.run midpointAlgo L σ c₀ t)‖ ≤
      (1 / 2 : ℝ)^t * ‖Theorems.gap c₀‖ := by
  induction t with
  | zero => simp [Theorems.run]
  | succ t ih =>
      rw [Theorems.run, midpoint_gap_step, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (roundFactor_nonneg _)]
      calc
        _ ≤ (1/2 : ℝ) * ‖Theorems.gap (Theorems.run midpointAlgo L σ c₀ t)‖ :=
          mul_le_mul_of_nonneg_right (roundFactor_le_half _ (hσ t)) (norm_nonneg _)
        _ ≤ (1/2 : ℝ) * ((1/2 : ℝ)^t * ‖Theorems.gap c₀‖) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by rw [pow_succ]; ring

/-- Gap norms converge to zero under nonempty rounds; fairness is not needed. -/
theorem midpoint_gap_tendsto_zero (L : Theorems.Frames) (σ : RoundSchedule (Fin 2))
    (hσ : ∀ t, (σ t).Nonempty) (c₀ : Fin 2 → Theorems.P) :
    Filter.Tendsto (fun t => ‖Theorems.gap (Theorems.run midpointAlgo L σ c₀ t)‖)
      Filter.atTop (nhds 0) := by
  have hp : Filter.Tendsto (fun t : ℕ => (1/2 : ℝ)^t) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hb : Filter.Tendsto (fun t : ℕ => (1/2 : ℝ)^t * ‖Theorems.gap c₀‖)
      Filter.atTop (nhds 0) := by simpa using hp.mul_const ‖Theorems.gap c₀‖
  exact squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
    (Filter.Eventually.of_forall (midpoint_gap_norm_bound L σ hσ c₀)) hb

/-- Operational executions agree when schedule prefixes agree. -/
theorem midpoint_run_prefix_congr (L : Theorems.Frames)
    (σ τ : RoundSchedule (Fin 2)) (c₀ : Fin 2 → Theorems.P) (t : ℕ)
    (h : ∀ j < t, σ j = τ j) :
    Theorems.run midpointAlgo L σ c₀ t = Theorems.run midpointAlgo L τ c₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [Theorems.run, Theorems.run, ih (by intro j hj; exact h j (by omega)), h t (by omega)]

/-- Every position in the operational midpoint execution is independent of fixed frames. -/
theorem midpoint_run_frames_congr (L L' : Theorems.Frames)
    (σ : RoundSchedule (Fin 2)) (c₀ : Fin 2 → Theorems.P) (t : ℕ) :
    Theorems.run midpointAlgo L σ c₀ t = Theorems.run midpointAlgo L' σ c₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      funext i
      rw [Theorems.run, Theorems.run, midpoint_step_position, midpoint_step_position, ih]

/-- Translating the initial configuration translates every operational position. -/
theorem midpoint_translation_covariant (L : Theorems.Frames)
    (σ : RoundSchedule (Fin 2)) (c₀ : Fin 2 → Theorems.P) (v : Theorems.P)
    (t : ℕ) (i : Fin 2) :
    Theorems.run midpointAlgo L σ (fun j => c₀ j + v) t i =
      Theorems.run midpointAlgo L σ c₀ t i + v := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
      rw [Theorems.run, Theorems.run, midpoint_step_position, midpoint_step_position,
        ih i, ih (Theorems.other i)]
      by_cases hi : i ∈ σ t
      · simp only [hi, ↓reduceIte, TwoSsync.midpoint]
        module
      · simp [hi]

/-- Without both-active rounds, gap evolution depends only on the singleton profile,
not which robot moves, the absolute positions, or the fixed frames. -/
theorem midpoint_gap_same_activity_profile (L L' : Theorems.Frames)
    (σ τ : RoundSchedule (Fin 2)) (c₀ d₀ : Fin 2 → Theorems.P) (t : ℕ)
    (hstart : Theorems.gap c₀ = Theorems.gap d₀)
    (hσ : ∀ j < t, σ j ≠ Set.univ) (hτ : ∀ j < t, τ j ≠ Set.univ)
    (hprofile : ∀ j < t, oneActive σ j ↔ oneActive τ j) :
    Theorems.gap (Theorems.run midpointAlgo L σ c₀ t) =
      Theorems.gap (Theorems.run midpointAlgo L' τ d₀ t) := by
  rw [midpoint_gap_singletons L σ c₀ t hσ, midpoint_gap_singletons L' τ d₀ t hτ,
    singletonCount_congr σ τ t hprofile, hstart]

end MobilityMatters.Variants.Gathering.MidpointSchedules
