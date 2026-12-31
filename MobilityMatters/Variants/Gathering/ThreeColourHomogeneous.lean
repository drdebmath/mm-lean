module

public import MobilityMatters.Survey.Gathering.ThreeColourContraction
public import MobilityMatters.Variants.Gathering.ThreeColourPhases

@[expose] public section

/-!
# The homogeneous branch of the three-colour program

If every configuration is monochromatic A or monochromatic B, nonempty
SSYNC rounds must activate every robot. Starting in A, the program alternates
A and B; every second round is an actual simultaneous move to the centre.
The geometric contraction theorem therefore gives finite attainment.

## Survey linkage (artifact audit, hub task 334, 22 Nov 2026)

Classification: **(b) a supporting lemma file**. Its user is `Survey/Gathering/ThreeColourSolves.lean`
(`homogeneous_attains` in `global_gathers`), whose `algorithm_solves` is the global solving witness of
`OneColourLower` for the record `gathering/lights-ssync/lower_bound/Prencipe2007Impossibility`
(`Claims.gathering.obligation_lb_Prencipe2007Impossibility_lights_ssync_0`, discharged in
`Survey/Gathering/Proofs.lean`), and whose `global_gathers` is used by `LightsAsyncSolves.lean` for
`.../lights-async/lower_bound/Prencipe2007Impossibility`. It proves no obligation itself.
-/

namespace MobilityMatters.Variants.Gathering.ThreeColourHomogeneous

open Classical MobilityMatters.Plane MobilityMatters.Schedule
open MobilityMatters.Variants.Gathering.ThreeColourWitness
open MobilityMatters.Variants.Gathering.ThreeColourPhases
open MobilityMatters.Survey.Gathering.ThreeColourContraction

/-- A homogeneous colour class contains exactly all occupied positions. -/
theorem support_same {cfg : Config} {c : Fin 3}
    (h : ∀ i, (cfg i).2 = c) : support cfg c = positions (fun i => (cfg i).1) := by
  simp [support, positions, h]

/-- Other colours have empty support in a homogeneous configuration. -/
theorem support_other {cfg : Config} {c d : Fin 3}
    (h : ∀ i, (cfg i).2 = c) (hne : c ≠ d) : support cfg d = ∅ := by
  simp [support, h, hne]

/-- In all A, every active robot changes to B and stays. -/
theorem globalRule_allA {cfg : Config} (h : ∀ i, (cfg i).2 = A) (i : Fin 3) :
    globalRule cfg i = (B, (cfg i).1) := by
  have hb := support_other h (show A ≠ B by decide)
  have hc := support_other h (show A ≠ C by decide)
  simp [globalRule, hb, hc]

/-- In all B, every active robot changes to A and moves to the centre. -/
theorem globalRule_allB {cfg : Config} (h : ∀ i, (cfg i).2 = B) (i : Fin 3) :
    globalRule cfg i = (A, centre (positions (fun j => (cfg j).1))) := by
  have ha := support_other h (show B ≠ A by decide)
  have hc := support_other h (show B ≠ C by decide)
  have hb := support_same h
  have hn := positions_nonempty (fun j => (cfg j).1)
  simp [globalRule, ha, hc, hb, hn.ne_empty]

/-- A nonempty round between homogeneous A/B configurations is fully active. -/
theorem homogeneous_round_full {cfg cfg' : Config} (active : Set (Fin 3))
    (τ : Fin 3 → ℝ) (ha : active.Nonempty)
    (h : (∀ i, (cfg i).2 = A) ∨ (∀ i, (cfg i).2 = B))
    (h' : (∀ i, (cfg' i).2 = A) ∨ (∀ i, (cfg' i).2 = B))
    (hr : cfg' = globalStep active τ cfg) : active = Set.univ := by
  obtain ⟨k, hk⟩ := ha
  apply Set.eq_univ_of_forall
  intro i
  rcases h with h | h <;> rcases h' with h' | h'
  · have hk' := h' k
    simp [hr, globalStep, hk, globalRule_allA h, A, B, colorA, colorB] at hk'
  · by_contra hi
    have hi' := h' i
    simp [hr, globalStep, hi, h i, A, B, colorA, colorB] at hi'
  · by_contra hi
    have hi' := h' i
    simp [hr, globalStep, hi, h i, A, B, colorA, colorB] at hi'
  · have hk' := h' k
    simp [hr, globalStep, hk, globalRule_allB h, A, B, colorA, colorB] at hk'

/-- The actual trace alternates A and B, and every odd round is a centre move. -/
theorem homogeneous_trace (cfg : ℕ → Config) (σ : RoundSchedule (Fin 3))
    (τ : ℕ → Fin 3 → ℝ) (hactive : ∀ t, (σ t).Nonempty)
    (h0 : ∀ i, (cfg 0 i).2 = A)
    (hhom : ∀ t, (∀ i, (cfg t i).2 = A) ∨ (∀ i, (cfg t i).2 = B))
    (hrec : ∀ t, cfg (t + 1) = globalStep (σ t) (τ t) (cfg t)) :
    (∀ t, σ t = Set.univ) ∧
    (∀ t i, (cfg (2 * t) i).2 = A ∧ (cfg (2 * t + 1) i).2 = B) ∧
    (∀ t i, (cfg (2 * t + 1) i).1 = (cfg (2 * t) i).1) ∧
    (∀ t i, (cfg (2 * (t + 1)) i).1 =
      stopPoint (cfg (2 * t) i).1
        (centre (positions (fun j => (cfg (2 * t) j).1))) (τ (2 * t + 1) i) 1) := by
  have hfull : ∀ t, σ t = Set.univ := fun t =>
    homogeneous_round_full (σ t) (τ t) (hactive t) (hhom t) (hhom (t + 1)) (hrec t)
  have hsA (t : ℕ) (h : ∀ i, (cfg t i).2 = A) (i : Fin 3) :
      cfg (t + 1) i = ((cfg t i).1, B) := by
    rw [hrec t]
    simp [globalStep, hfull t, globalRule_allA h, stopPoint]
  have hsB (t : ℕ) (h : ∀ i, (cfg t i).2 = B) (i : Fin 3) :
      cfg (t + 1) i =
        (stopPoint (cfg t i).1 (centre (positions (fun j => (cfg t j).1))) (τ t i) 1, A) := by
    rw [hrec t]
    simp [globalStep, hfull t, globalRule_allB h]
  have hparity : ∀ t, (∀ i, (cfg (2 * t) i).2 = A) ∧
      (∀ i, (cfg (2 * t + 1) i).2 = B) := by
    intro t
    induction t with
    | zero =>
      refine ⟨h0, ?_⟩
      intro i
      simpa using congrArg Prod.snd (hsA 0 h0 i)
    | succ t ih =>
      have heven : ∀ i, (cfg (2 * (t + 1)) i).2 = A := by
        intro i
        simpa [Nat.mul_add, Nat.add_assoc] using congrArg Prod.snd (hsB (2 * t + 1) ih.2 i)
      refine ⟨heven, ?_⟩
      intro i
      exact congrArg Prod.snd (hsA (2 * (t + 1)) heven i)
  refine ⟨hfull, (fun t i => ⟨(hparity t).1 i, (hparity t).2 i⟩), ?_, ?_⟩
  · intro t i
    simpa only using congrArg (fun z : P × Fin 3 => z.1) (hsA (2 * t) (hparity t).1 i)
  · intro t i
    have hp : (fun j => (cfg (2 * t + 1) j).1) = fun j => (cfg (2 * t) j).1 := by
      funext j
      simpa only using congrArg (fun z : P × Fin 3 => z.1) (hsA (2 * t) (hparity t).1 j)
    have hm := congrArg Prod.fst (hsB (2 * t + 1) (hparity t).2 i)
    have hpi : (cfg (2 * t + 1) i).1 = (cfg (2 * t) i).1 := by
      simpa only using congrArg (fun z : P × Fin 3 => z.1) (hsA (2 * t) (hparity t).1 i)
    rw [hpi, hp] at hm
    simpa [Nat.mul_add, Nat.add_assoc] using hm

/-- Homogeneous A/B traces of the actual rule attain gathering in finite time. -/
theorem homogeneous_attains (cfg : ℕ → Config) (σ : RoundSchedule (Fin 3))
    (τ : ℕ → Fin 3 → ℝ) (hactive : ∀ t, (σ t).Nonempty)
    (h0 : ∀ i, (cfg 0 i).2 = A)
    (hhom : ∀ t, (∀ i, (cfg t i).2 = A) ∨ (∀ i, (cfg t i).2 = B))
    (hrec : ∀ t, cfg (t + 1) = globalStep (σ t) (τ t) (cfg t)) :
    ∃ T, ∀ i j, (cfg T i).1 = (cfg T j).1 := by
  have ht := homogeneous_trace cfg σ τ hactive h0 hhom hrec
  obtain ⟨T, hT⟩ := centre_moves_attain (fun t i => (cfg (2 * t) i).1)
    (fun t i => τ (2 * t + 1) i) ht.2.2.2
  exact ⟨2 * T, hT⟩

/-- Every nonempty colour support is a singleton once all robots coincide. -/
theorem support_at_point {cfg : Config} {g : P} (hg : ∀ i, (cfg i).1 = g)
    (c : Fin 3) (hs : (support cfg c).Nonempty) : support cfg c = {g} := by
  ext p
  constructor
  · intro hp
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp
    simpa only [Finset.mem_singleton] using hj.symm.trans (hg j)
  · intro hp
    have hp' : p = g := Finset.mem_singleton.mp hp
    obtain ⟨q, hq⟩ := hs
    obtain ⟨j, hj, _⟩ := Finset.mem_image.mp hq
    exact Finset.mem_image.mpr ⟨j, hj, (hg j).trans hp'.symm⟩

/-- Every branch of the actual rule keeps a gathered robot at the common point,
regardless of its colour. -/
theorem globalRule_at_point {cfg : Config} {g : P}
    (hg : ∀ i, (cfg i).1 = g) (i : Fin 3) : (globalRule cfg i).2 = g := by
  have hc (c : Fin 3) (hs : (support cfg c).Nonempty) : centre (support cfg c) = g := by
    rw [support_at_point hg c hs, centre_singleton]
  simp only [globalRule]
  split_ifs <;> simp_all [Finset.nonempty_iff_ne_empty]

/-- Gathering is preserved by every later active set and every interruption. -/
theorem globalStep_at_point {cfg : Config} {g : P}
    (hg : ∀ i, (cfg i).1 = g) (active : Set (Fin 3)) (τ : Fin 3 → ℝ)
    (i : Fin 3) : (globalStep active τ cfg i).1 = g := by
  have hd := globalRule_at_point hg i
  by_cases hi : i ∈ active
  · simp only [globalStep, hi, ↓reduceIte]
    change stopPoint (cfg i).1 (globalRule cfg i).2 (τ i) 1 = g
    rw [hd, hg i]
    exact stopPoint_eq_target_of_dist_le one_pos (by simp)
  · simpa [globalStep, hi] using hg i

end MobilityMatters.Variants.Gathering.ThreeColourHomogeneous
