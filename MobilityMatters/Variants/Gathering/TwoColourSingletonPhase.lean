module

public import MobilityMatters.Variants.Gathering.TwoColourSnapshot
public import MobilityMatters.Plane.FairTargetCapture

@[expose] public section

/-!
# The singleton-A phase of the two-colour subroutine gathers

Source: Terai2023Gathering, Algorithm 1, the final phase of Lemma 14 (PDF
pp. 19--20): once every A light sits at one point `g`, each robot computes `g`
as its destination. This file proves that the A support stays `{g}` under the
actual non-rigid SSYNC step `globalStep`, for every activation set and every
travel choice, and that a fair schedule then gathers every robot at `g`.

The update equations are derived from `globalRule`, not assumed. B robots
already at `g` may turn A; they stay at `g`, so the A support is unchanged.
No claim is made about reaching the singleton-A phase (Lemmas 9--13), about
the Lemma 8 reduction, or about Theorem 5.
-/

namespace MobilityMatters.Variants.Gathering.TwoColourProgram

open Classical MobilityMatters MobilityMatters.Plane MobilityMatters.Schedule

variable {n : ℕ}

/-- A move whose destination is its start point `p` ends at `p`, for all real `τ` and `δ`
(no sign or range condition). Used in `IsSingletonAStep.supportA` below and in
`TwoColourCounterexample`, `TwoColourAwareRules` and `TwoColourAwarePhasesB`. -/
theorem stopPoint_self (p : P) (τ δ : ℝ) : stopPoint p p τ δ = p := by
  unfold stopPoint
  split_ifs <;> simp

/-- One actual step from a singleton-A configuration: every active robot moves
toward `g`, and inactive robots stay put. -/
theorem globalStep_position_A_singleton {cfg : Config n} {g : P}
    (hA : support cfg A = {g}) (δ : ℝ) (act : Set (Fin n)) (τ : Fin n → ℝ)
    (i : Fin n) :
    (globalStep δ act τ cfg i).1 =
      if i ∈ act then stopPoint (cfg i).1 g (τ i) δ else (cfg i).1 := by
  unfold globalStep
  split_ifs
  · simp only [globalRule_A_singleton_destination hA i]
  · rfl

/-- What one round must do from a singleton-A configuration at `g`: active
robots move toward `g`, active A robots stay A, active robots away from `g`
are B, and inactive robots keep position and light. B robots at `g` may take
either light, so the native engine's choice of LDS endpoints is left free. -/
structure IsSingletonAStep (g : P) (δ : ℝ) (act : Set (Fin n)) (τ : Fin n → ℝ)
    (cfg cfg' : Config n) : Prop where
  pos : ∀ i, (cfg' i).1 = if i ∈ act then stopPoint (cfg i).1 g (τ i) δ else (cfg i).1
  keepA : ∀ i, i ∈ act → (cfg i).2 = A → (cfg' i).2 = A
  awayB : ∀ i, i ∈ act → (cfg i).1 ≠ g → (cfg' i).2 = B
  idle : ∀ i, i ∉ act → (cfg' i).2 = (cfg i).2

/-- The singleton-A support is invariant under every such round. -/
theorem IsSingletonAStep.supportA {cfg cfg' : Config n} {g : P} {δ : ℝ}
    {act : Set (Fin n)} {τ : Fin n → ℝ} (h : IsSingletonAStep g δ act τ cfg cfg')
    (hA : support cfg A = {g}) : support cfg' A = {g} := by
  ext x
  rw [mem_support_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨j, hjc, rfl⟩
    by_cases hj : j ∈ act
    · by_cases hp : (cfg j).1 = g
      · simp [h.pos j, hj, hp, stopPoint_self]
      · rw [h.awayB j hj hp] at hjc
        exact absurd hjc (by decide)
    · rw [h.idle j hj] at hjc
      simpa [h.pos j, hj] using position_eq_of_A hA j hjc
  · intro hx
    rw [hx]
    have hg : g ∈ support cfg A := by rw [hA]; exact Finset.mem_singleton_self g
    obtain ⟨j, hjc, hjp⟩ := (mem_support_iff cfg A g).mp hg
    refine ⟨j, ?_, ?_⟩
    · by_cases hj : j ∈ act
      · exact h.keepA j hj hjc
      · rw [h.idle j hj]
        exact hjc
    · rw [h.pos j]
      split_ifs
      · rw [hjp, stopPoint_self]
      · exact hjp

/-- The analytical step `globalStep` is such a round. -/
theorem globalStep_isSingletonAStep {cfg : Config n} {g : P}
    (hA : support cfg A = {g}) (δ : ℝ) (act : Set (Fin n)) (τ : Fin n → ℝ) :
    IsSingletonAStep g δ act τ cfg (globalStep δ act τ cfg) where
  pos := globalStep_position_A_singleton hA δ act τ
  keepA := fun i hi hc => by
    simp [globalStep, hi, globalRule_A_singleton_of_colour hA i hc]
  awayB := fun i hi hp => by
    simp [globalStep, hi, globalRule_A_singleton_of_ne hA i hp]
  idle := fun i hi => by simp [globalStep, hi]

/-- If the A support of `cfg` is `{g}`, it is still `{g}` after one step `globalStep`, for every
activation set `act`, all travel parameters `τ` and every real `δ`. This is
`IsSingletonAStep.supportA` applied to `globalStep_isSingletonAStep`. -/
theorem globalStep_support_A_singleton {cfg : Config n} {g : P}
    (hA : support cfg A = {g}) (δ : ℝ) (act : Set (Fin n)) (τ : Fin n → ℝ) :
    support (globalStep δ act τ cfg) A = {g} :=
  (globalStep_isSingletonAStep hA δ act τ).supportA hA

/-- From a singleton-A configuration, every fair execution whose rounds are
singleton-A rounds gathers all robots at the A point and keeps them there. -/
theorem singletonA_gathers_of_steps {σ : RoundSchedule (Fin n)} (hfair : σ.Fair)
    {δ : ℝ} (hδ : 0 < δ) (cfg : ℕ → Config n) (g : P) (τ : ℕ → Fin n → ℝ)
    (hA : support (cfg 0) A = {g})
    (hrec : ∀ t, support (cfg t) A = {g} →
      IsSingletonAStep g δ (σ t) (τ t) (cfg t) (cfg (t + 1))) :
    ∃ T, ∀ t ≥ T, ∀ i, (cfg t i).1 = g ∧ support (cfg t) A = {g} := by
  have hinv : ∀ t, support (cfg t) A = {g} := by
    intro t
    induction t with
    | zero => exact hA
    | succ t ih => exact (hrec t ih).supportA ih
  have hstep : ∀ t i,
      (i ∈ σ t → (cfg (t + 1) i).1 = stopPoint (cfg t i).1 g (τ t i) δ) ∧
      (i ∉ σ t → (cfg (t + 1) i).1 = (cfg t i).1) := by
    intro t i
    rw [(hrec t (hinv t)).pos i]
    exact ⟨fun h => by simp [h], fun h => by simp [h]⟩
  obtain ⟨T, hT⟩ := fair_fixed_target_capture σ hfair (fun t i => (cfg t i).1) g τ hδ hstep
  exact ⟨T, fun t ht i => ⟨hT t ht i, hinv t⟩⟩

/-- Lemma 14's last phase for the analytical step. -/
theorem singletonA_phase_gathers {σ : RoundSchedule (Fin n)} (hfair : σ.Fair)
    {δ : ℝ} (hδ : 0 < δ) (cfg : ℕ → Config n) (g : P) (τ : ℕ → Fin n → ℝ)
    (hA : support (cfg 0) A = {g})
    (hrec : ∀ t, cfg (t + 1) = globalStep δ (σ t) (τ t) (cfg t)) :
    ∃ T, ∀ t ≥ T, ∀ i, (cfg t i).1 = g ∧ support (cfg t) A = {g} :=
  singletonA_gathers_of_steps hfair hδ cfg g τ hA fun t ht => by
    rw [hrec t]
    exact globalStep_isSingletonAStep ht δ (σ t) (τ t)

end MobilityMatters.Variants.Gathering.TwoColourProgram
