module

public import MobilityMatters.Survey.Gathering.TwoColourNativeSnapshot
public import MobilityMatters.Variants.Gathering.TwoColourSingletonPhase

@[expose] public section

/-!
# Native executions of the two-colour program in the singleton-A phase

Source: Terai2023Gathering, Algorithm 1 and the last phase of Lemma 14 (PDF
pp. 15, 19--20). In a configuration whose A lights all sit at one point `g`,
the actual anonymous view of every robot, in its own frame, yields `g` as its
destination; A robots stay A and robots away from `g` stay B. So every round
of the actual engine is a singleton-A round, and every fair SSYNC execution of
the native program from such a configuration gathers at `g`.

The light that a B robot at `g` adopts depends on the local ordering of the
longest-distance endpoints and is not claimed to be frame-independent; the
invariant does not need it. Reaching the singleton-A phase (Lemmas 9--13), the
Lemma 8 reduction and Theorem 5 are not proved here.
-/

namespace MobilityMatters.Survey.Gathering.TwoColourNativeSnapshot

open Classical MobilityMatters MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Schedule MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Variants.Gathering.TwoColourProgram

variable {n : ℕ}

/-- Distinct points `x` and `y` have distinct local coordinates in every frame `F`. Used in
`native_rule_singleton` for a robot away from `g`. -/
theorem toLocal_ne (F : Frame) {x y : P} (h : x ≠ y) : F.toLocal x ≠ F.toLocal y := by
  intro he
  apply h
  have hg := congrArg F.toGlobal he
  simpa only [Frame.toGlobal_toLocal] using hg

/-- If the A lights of `cfg` all sit at the one point `g`, then in the frame `F` the A lights of
`localConfig F cfg` all sit at the one point `F.toLocal g`. Used in `native_rule_singleton`. -/
theorem support_localConfig_singleton (F : Frame)
    {cfg : Variants.Gathering.TwoColourProgram.Config n} {g : P}
    (hA : support cfg A = {g}) : support (localConfig F cfg) A = {F.toLocal g} := by
  rw [support_localConfig, hA, Finset.image_singleton]

/-- The native rule in a singleton-A configuration: the destination, mapped
back to global coordinates, is `g`; A robots stay A; robots away from `g` are B. -/
theorem native_rule_singleton (adv : PlaneAdv n)
    {cfg : Variants.Gathering.TwoColourProgram.Config n} {g : P}
    (hA : support cfg A = {g}) (i : Fin n) :
    (adv.frames i).toGlobal (fullLightRule (actualView adv cfg i)).2 = g ∧
      ((cfg i).2 = A → (fullLightRule (actualView adv cfg i)).1 = A) ∧
      ((cfg i).1 ≠ g → (fullLightRule (actualView adv cfg i)).1 = B) := by
  have hA' := support_localConfig_singleton (adv.frames i) hA
  rw [fullLightRule_actual]
  refine ⟨?_, fun hc => ?_, fun hp => ?_⟩
  · rw [globalRule_A_singleton_destination hA' i, Frame.toGlobal_toLocal]
  · rw [globalRule_A_singleton_of_colour hA' i hc]
  · rw [globalRule_A_singleton_of_ne hA' i (toLocal_ne _ hp)]

/-- Position and light projection of one actual engine round. -/
theorem native_step_eq (active : Set (Fin n)) (adv : PlaneAdv n)
    (cfg : Configuration (PlaneAlgo.system axes_lights_ssync (planeAlgorithm n))
      (planeState axes_lights_ssync.memory)) (i : Fin n) :
    (Common.step (PlaneAlgo.system axes_lights_ssync (planeAlgorithm n))
      (PlaneAlgo.algorithm axes_lights_ssync (planeAlgorithm n)) active adv cfg i).1 =
      if i ∈ active then
        (stopPoint (cfg i).1.1 ((adv.frames i).toGlobal
            (fullLightRule (actualView adv (fun j => (cfg j).1) i)).2) (adv.travel i) 1,
          (fullLightRule (actualView adv (fun j => (cfg j).1) i)).1)
      else (cfg i).1 := by
  by_cases hi : i ∈ active
  all_goals simp only [Common.step, hi, ↓reduceIte]
  rfl

/-- Every actual round from a singleton-A configuration is a singleton-A round. -/
theorem native_isSingletonAStep (active : Set (Fin n)) (adv : PlaneAdv n)
    (cfg : Configuration (PlaneAlgo.system axes_lights_ssync (planeAlgorithm n))
      (planeState axes_lights_ssync.memory)) {g : P}
    (hA : support (fun j => (cfg j).1) A = {g}) :
    IsSingletonAStep g 1 active adv.travel (fun j => (cfg j).1)
      (fun j => (Common.step (PlaneAlgo.system axes_lights_ssync (planeAlgorithm n))
        (PlaneAlgo.algorithm axes_lights_ssync (planeAlgorithm n)) active adv cfg j).1) where
  pos := fun i => by
    rw [native_step_eq]
    by_cases hi : i ∈ active
    · simp only [hi, ↓reduceIte, (native_rule_singleton adv hA i).1]
    · simp only [hi, ↓reduceIte]
  keepA := fun i hi hc => by
    rw [native_step_eq]
    simp only [hi, ↓reduceIte]
    exact (native_rule_singleton adv hA i).2.1 hc
  awayB := fun i hi hp => by
    rw [native_step_eq]
    simp only [hi, ↓reduceIte]
    exact (native_rule_singleton adv hA i).2.2 hp
  idle := fun i hi => by
    rw [native_step_eq]
    simp only [hi, ↓reduceIte]

/-- Every fair SSYNC execution of the native two-colour program that reaches a
singleton-A configuration gathers all robots at the A point. -/
theorem native_singletonA_gathers
    (e : Execution ((planeAlgorithm n).system axes_lights_ssync)
      ((planeAlgorithm n).algorithm axes_lights_ssync))
    (hss : SSExec e) (T₀ : ℕ) {g : P}
    (hA : support (fun i => (e.conf T₀ i).1) A = {g}) :
    ∃ T, ∀ t ≥ T, ∀ i, (e.conf t i).1.1 = g := by
  have hfair : RoundSchedule.Fair (fun t => e.sched (T₀ + t)) := by
    intro i t
    obtain ⟨u, hu, hi⟩ := hss.2 i (T₀ + t)
    refine ⟨u - T₀, by omega, ?_⟩
    simpa only [Nat.add_sub_of_le (by omega : T₀ ≤ u)] using hi
  obtain ⟨D, hD⟩ := singletonA_gathers_of_steps hfair one_pos
    (fun t i => (e.conf (T₀ + t) i).1) g (fun t => (e.adv (T₀ + t)).travel) hA
    (fun t ht => by
      have hs := native_isSingletonAStep (e.sched (T₀ + t)) (e.adv (T₀ + t))
        (e.conf (T₀ + t)) ht
      rw [← e.step_eq (T₀ + t)] at hs
      simpa only [Nat.add_assoc] using hs)
  refine ⟨T₀ + D, fun t ht i => ?_⟩
  have hh := (hD (t - T₀) (by omega) i).1
  rw [Nat.add_sub_of_le (by omega : T₀ ≤ t)] at hh
  exact hh

end MobilityMatters.Survey.Gathering.TwoColourNativeSnapshot
