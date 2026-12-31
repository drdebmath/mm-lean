module

public import MobilityMatters.Variants.Gathering.ThreeColourWitness
public import MobilityMatters.Plane.FairTargetCapture

@[expose] public section

/-!
# Global three-colour rule and the stable C phase

The rule is defined on the actual global configuration (positions and colours),
so its branch choices do not depend on a robot's frame.  Colours are those of
`ThreeColourWitness`: A = 0, B = 1, C = 2.  The C-phase theorem proves capture
when the C robots already occupy one point and at least one C robot exists.

**Survey linkage (artifact audit, hub task 335, 21 Nov 2026).** Classification (b), supporting lemma file. `globalRule`, `globalStep` and `C_phase_gathers` are used by `ThreeColourMixed`, `ThreeColourHomogeneous`, `Survey.Gathering.ThreeColourNative`, `Survey.Gathering.ThreeColourReachability` and `Survey.Gathering.ThreeColourSolves.global_gathers`, hence by the solver witness `ThreeColourSolves.algorithm_solves` of `model_lights_ssync` (non-vacuity of record `gathering/lights-ssync/lower_bound/Prencipe2007Impossibility`; see `ThreeColourMixed`).
-/

namespace MobilityMatters.Variants.Gathering.ThreeColourPhases

open Classical
open MobilityMatters
open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Variants.Gathering.ThreeColourWitness

abbrev Config := Fin 3 → P × Fin 3

/-- The support of the positions occupied by robots of colour `c`. -/
noncomputable def support (cfg : Config) (c : Fin 3) : Finset P :=
  (Finset.univ.filter fun i : Fin 3 => (cfg i).2 = c).image fun i => (cfg i).1

def A : Fin 3 := colorA
def B : Fin 3 := colorB
def C : Fin 3 := colorC

/-- One global rule-table entry: output colour and destination. -/
noncomputable def globalRule (cfg : Config) (i : Fin 3) : Fin 3 × P := by
  let own := (cfg i).2
  let a := support cfg A
  let b := support cfg B
  let c := support cfg C
  by_cases hc : c.Nonempty
  · exact if own = C then (C, (cfg i).1) else (own, centre c)
  · by_cases hb : b = ∅
    · exact (B, (cfg i).1)
    · by_cases ha : a = ∅
      · exact (A, centre (support cfg A ∪ support cfg B ∪ support cfg C))
      · exact if own = B then (B, (cfg i).1)
        else if own = A then
          if (cfg i).1 = centre b then (C, (cfg i).1)
          else (A, centre b)
        else (own, (cfg i).1)

/-- Global active step, using the actual non-rigid stopping rule with `δ = 1`. -/
noncomputable def globalStep (active : Set (Fin 3)) (τ : Fin 3 → ℝ)
    (cfg : Config) : Config := fun i =>
  if i ∈ active then
    let r := globalRule cfg i
    (stopPoint (cfg i).1 r.2 (τ i) 1, r.1)
  else cfg i

private theorem support_eq_singleton_of_all_at {cfg : Config} {g : P} {c : Fin 3}
    (h : ∀ i, (cfg i).2 = c → (cfg i).1 = g)
    (hex : ∃ i, (cfg i).2 = c) : support cfg c = {g} := by
  classical
  ext p
  simp only [support, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact h i hi
  · intro hp
    subst p
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, hi, h i hi⟩

/-- In the C phase, C robots stay at their common point, every other robot
moves toward that point, and no robot changes colour. -/
theorem globalRule_C_phase {cfg : Config} {g : P}
    (hC : ∃ i, (cfg i).2 = C)
    (hAt : ∀ i, (cfg i).2 = C → (cfg i).1 = g) (i : Fin 3) :
    (globalRule cfg i).1 = (cfg i).2 ∧
      (globalRule cfg i).2 = if (cfg i).2 = C then (cfg i).1 else g := by
  have hs : support cfg C = {g} := support_eq_singleton_of_all_at hAt hC
  simp [globalRule, hs, centre_singleton]
  by_cases hi : (cfg i).2 = C
  · simp [hi, hAt i hi]
  · simp [hi]

/-- If all C robots start together, the C support remains fixed; fair active
steps therefore gather every robot at their point by `fair_fixed_target_capture`.
The update equations are derived from `globalRule`, rather than assumed. -/
theorem C_phase_gathers {σ : RoundSchedule (Fin 3)} (hfair : σ.Fair)
    (cfg : ℕ → Config) (g : P) (τ : ℕ → Fin 3 → ℝ)
    (hC : ∃ i, (cfg 0 i).2 = C)
    (hAt : ∀ i, (cfg 0 i).2 = C → (cfg 0 i).1 = g)
    (hrec : ∀ t, cfg (t + 1) = globalStep (σ t) (τ t) (cfg t)) :
    ∃ T, ∀ t ≥ T, ∀ i, (cfg t i).1 = g ∧ (cfg t i).2 = (cfg 0 i).2 := by
  classical
  have phase : ∀ t i, (cfg t i).2 = (cfg 0 i).2 ∧
      ((cfg 0 i).2 = C → (cfg t i).1 = g) := by
    intro t
    induction t with
    | zero =>
      intro i
      constructor
      · rfl
      · intro hi
        exact hAt i hi
    | succ t ih =>
      intro i
      have hc : ∃ j, (cfg t j).2 = C := by
        obtain ⟨j, hj⟩ := hC
        exact ⟨j, (ih j).1.symm ▸ hj⟩
      have hAtT : ∀ j, (cfg t j).2 = C → (cfg t j).1 = g := by
        intro j hj
        apply (ih j).2
        exact (ih j).1.symm ▸ hj
      have hr := globalRule_C_phase (cfg := cfg t) (g := g) hc hAtT i
      constructor
      · rw [hrec t, globalStep]
        split_ifs with ha
        · exact hr.1.trans (ih i).1
        · exact (ih i).1
      · intro hiC
        rw [hrec t, globalStep]
        split_ifs with ha
        · have hiCt : (cfg t i).2 = C := (ih i).1.trans hiC
          have hit : (cfg t i).1 = g := hAtT i hiCt
          have hd : (globalRule (cfg t) i).2 = g := by simpa [hiCt, hit] using hr.2
          change stopPoint (cfg t i).1 (globalRule (cfg t) i).2 (τ t i) 1 = g
          rw [hd, hit]
          exact stopPoint_eq_target_of_dist_le one_pos (by simp)
        · exact (ih i).2 hiC
  let pos : ℕ → Fin 3 → P := fun t i => (cfg t i).1
  have hstep : ∀ t i,
      (i ∈ σ t → pos (t + 1) i = stopPoint (pos t i) g (τ t i) 1) ∧
      (i ∉ σ t → pos (t + 1) i = pos t i) := by
    intro t i
    have hc : ∃ j, (cfg t j).2 = C := by
      obtain ⟨j, hj⟩ := hC
      exact ⟨j, (phase t j).1.symm ▸ hj⟩
    have hAtT : ∀ j, (cfg t j).2 = C → (cfg t j).1 = g := by
      intro j hj
      apply (phase t j).2
      exact (phase t j).1.symm ▸ hj
    have hr := globalRule_C_phase (cfg := cfg t) (g := g) hc hAtT i
    constructor
    · intro hi
      change (cfg (t + 1) i).1 = _
      rw [hrec t, globalStep]
      simp only [hi, ↓reduceIte]
      change stopPoint (cfg t i).1 (globalRule (cfg t) i).2 (τ t i) 1 =
        stopPoint (cfg t i).1 g (τ t i) 1
      have hd : (globalRule (cfg t) i).2 = g := by
        by_cases hc : (cfg t i).2 = C
        · simpa [hc, hAtT i hc] using hr.2
        · simpa [hc] using hr.2
      rw [hd]
    · intro hi
      change (cfg (t + 1) i).1 = _
      rw [hrec t, globalStep]
      simp only [hi, ↓reduceIte]
      rfl
  obtain ⟨T, hT⟩ := fair_fixed_target_capture σ hfair pos g (fun t i => τ t i) (δ := 1) one_pos hstep
  refine ⟨T, ?_⟩
  intro t ht i
  refine ⟨hT t ht i, ?_⟩
  exact (phase t i).1

end MobilityMatters.Variants.Gathering.ThreeColourPhases
