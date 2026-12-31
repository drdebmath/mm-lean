module

public import MobilityMatters.Variants.ObliviousExploration.CorrectedThreeCycle
public import MobilityMatters.Survey.ObliviousExploration.SourceOperational

@[expose] public section

/-!
# An actual native legitimate execution of the corrected program

The execution below is computed by the actual native program from its full
count views. Its three legitimate moves translate every robot by one node.
The endpoint is a successful fair FSYNC execution from a legitimate start;
by itself it is not an all-start or all-scheduler solver certificate. That
certificate is `CorrectedThreeSource.correctedThree_sourceTask`.

**Survey linkage (artifact audit, hub task 336, 21 Nov 2026).** Classification (b), supporting lemma file of the corrected three-robot exclusive perpetual exploration chain. The chain ends in `CorrectedThreeSource.correctedThree_sourceTask`, which is used by `Survey.ObliviousExploration.GeneratedRing.correctedThree_solves` and `exclusive_met`. Those prove `Survey.ObliviousExploration.GeneratedRingUpper.berard_generated`, i.e. record `oblivious-exploration/ring-exclusive-perpetual/result/Berard2016Formal` (`Claims.oblivious_exploration.obligation_Berard2016Formal_ring_exclusive_perpetual_1`), and `blin_generated`, i.e. record `.../result/Blin2010Exclusive` (`obligation_Blin2010Exclusive_ring_exclusive_perpetual_0`). The canonical signed trace defined here is used by `CorrectedThreeFairCycle` (its importer) for both orientations of the legitimate cycle.
-/

namespace MobilityMatters.Variants.ObliviousExploration.CorrectedThree

open Classical MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ObliviousExploration

noncomputable def canonicalStep (n : ℕ)
    (c : Configuration (obliviousRingSystem n 3 .strong) Unit) :=
  Common.step (obliviousRingSystem n 3 .strong) (program.toAlgorithm n .strong)
    Set.univ (fun _ => true) c

theorem canonicalStep_positions (n : ℕ) (hn : 10 ≤ n) (phase i : Fin 3)
    (base : ZMod n) :
    (canonicalStep n (configuration (legitimateGaps n hn phase) base) i).1.1 =
      if i=phase then positions (legitimateGaps n hn phase) base i-1
      else positions (legitimateGaps n hn phase) base i := by
  unfold canonicalStep
  simp only [Common.step, Set.mem_univ, ↓reduceIte, ObliviousRingProgram.toAlgorithm]
  rw [nativeLook]
  change (obliviousRingSystem n 3 .strong).move (fun _ => true)
    (fun j => (configuration (legitimateGaps n hn phase) base j).1) i
      (compute n (reading (rootedGaps (legitimateGaps n hn phase) i))) = _
  rw [legitimate_actions]
  by_cases hi : i=phase <;> simp [hi, obliviousRingSystem, ringSign, configuration]

theorem canonicalStep_L1 (n : ℕ) (hn : 10 ≤ n) (base : ZMod n) :
    canonicalStep n (configuration (legitimateGaps n hn 0) base) =
      configuration (legitimateGaps n hn 1) (base-1) := by
  funext i
  apply Prod.ext
  · apply Prod.ext
    · rw [canonicalStep_positions]
      change (_ : ZMod n)=_
      fin_cases i <;> simp [configuration, positions, legitimateGaps] <;> ring
    · exact @Subsingleton.elim Unit inferInstance _ _
  · exact @Subsingleton.elim Unit inferInstance _ _

theorem canonicalStep_L2 (n : ℕ) (hn : 10 ≤ n) (base : ZMod n) :
    canonicalStep n (configuration (legitimateGaps n hn 1) base) =
      configuration (legitimateGaps n hn 2) base := by
  funext i
  apply Prod.ext
  · apply Prod.ext
    · rw [canonicalStep_positions]
      change (_ : ZMod n)=_
      fin_cases i <;> simp [configuration, positions, legitimateGaps] <;> first | rfl | ring
    · exact @Subsingleton.elim Unit inferInstance _ _
  · exact @Subsingleton.elim Unit inferInstance _ _

theorem canonicalStep_L3 (n : ℕ) (hn : 10 ≤ n) (base : ZMod n) :
    canonicalStep n (configuration (legitimateGaps n hn 2) base) =
      configuration (legitimateGaps n hn 0) base := by
  funext i
  apply Prod.ext
  · apply Prod.ext
    · rw [canonicalStep_positions]
      change (_ : ZMod n)=_
      fin_cases i <;> simp [configuration, positions, legitimateGaps] <;> first | rfl | ring
    · exact @Subsingleton.elim Unit inferInstance _ _
  · exact @Subsingleton.elim Unit inferInstance _ _

/-- Three actual native rounds translate every robot one node in the same direction. -/
theorem canonical_three_steps (n : ℕ) (hn : 10 ≤ n) (base : ZMod n) :
    canonicalStep n (canonicalStep n (canonicalStep n
      (configuration (legitimateGaps n hn 0) base))) =
      configuration (legitimateGaps n hn 0) (base-1) := by
  rw [canonicalStep_L1 n hn, canonicalStep_L2 n hn, canonicalStep_L3 n hn]

noncomputable def canonicalTrace (n : ℕ) (hn : 10 ≤ n) (base : ZMod n)
    (t : ℕ) : Configuration (obliviousRingSystem n 3 .strong) Unit :=
  if t%3=0 then configuration (legitimateGaps n hn 0) (base-(t/3 : ℕ))
  else if t%3=1 then configuration (legitimateGaps n hn 1) (base-(t/3 : ℕ)-1)
  else configuration (legitimateGaps n hn 2) (base-(t/3 : ℕ)-1)

@[simp] theorem canonicalTrace_zero (n : ℕ) (hn : 10 ≤ n) (base : ZMod n) :
    canonicalTrace n hn base 0 = configuration (legitimateGaps n hn 0) base := by
  simp [canonicalTrace]

theorem canonicalTrace_next (n : ℕ) (hn : 10 ≤ n) (base : ZMod n) (t : ℕ) :
    canonicalTrace n hn base (t+1) = canonicalStep n (canonicalTrace n hn base t) := by
  have hmod : t%3<3 := Nat.mod_lt t (by decide)
  by_cases h0 : t%3=0
  · have h1 : (t+1)%3=1 := by omega
    have hnot0 : ¬(t+1)%3=0 := by omega
    have hq : (t+1)/3=t/3 := by omega
    simp only [canonicalTrace, ite_eq_left h0, ite_eq_right hnot0,
      ite_eq_left h1, hq]
    rw [canonicalStep_L1]
  · by_cases h1 : t%3=1
    · have h2 : (t+1)%3=2 := by omega
      have hnot0 : ¬(t+1)%3=0 := by omega
      have hnot1 : ¬(t+1)%3=1 := by omega
      have hq : (t+1)/3=t/3 := by omega
      simp only [canonicalTrace, ite_eq_right h0, ite_eq_left h1,
        ite_eq_right hnot0, ite_eq_right hnot1, hq]
      rw [canonicalStep_L2]
    · have h2 : t%3=2 := by omega
      have hnext : (t+1)%3=0 := by omega
      have hq : (t+1)/3=t/3+1 := by omega
      simp only [canonicalTrace, ite_eq_right h0, ite_eq_right h1,
        ite_eq_left hnext, hq]
      rw [canonicalStep_L3]
      congr 1
      push_cast
      ring

/-- An actual initialized execution of the native full-view corrected program. -/
noncomputable def canonicalExecution (n : ℕ) (hn : 10 ≤ n) (base : ZMod n) :
    Execution (obliviousRingSystem n 3 .strong) (program.toAlgorithm n .strong) where
  conf := canonicalTrace n hn base
  sched := fun _ => Set.univ
  adv := fun _ _ => true
  step_eq := canonicalTrace_next n hn base

theorem canonicalExecution_fsync (n : ℕ) (hn : 10 ≤ n) (base : ZMod n) :
    IsFSync (canonicalExecution n hn base).sched := fun _ => rfl

theorem canonicalExecution_fair (n : ℕ) (hn : 10 ≤ n) (base : ZMod n) :
    (canonicalExecution n hn base).sched.Fair := by
  intro i t
  exact ⟨t, le_rfl, Set.mem_univ i⟩

theorem canonicalExecution_initial (n : ℕ) (hn : 10 ≤ n) (base : ZMod n) :
    (canonicalExecution n hn base).conf 0 =
      initialConfiguration (obliviousRingSystem n 3 .strong) (program.toAlgorithm n .strong)
        (positions (legitimateGaps n hn 0) base) := by
  rw [show (canonicalExecution n hn base).conf 0=canonicalTrace n hn base 0 from rfl,
    canonicalTrace_zero]
  rfl

theorem canonicalTrace_at_three (n : ℕ) (hn : 10 ≤ n) (base : ZMod n) (q : ℕ) :
    canonicalTrace n hn base (q*3) =
      configuration (legitimateGaps n hn 0) (base-(q : ZMod n)) := by
  simp [canonicalTrace]

theorem positions_sub {n : ℕ} (g : Gaps n) (base shift : ZMod n) (i : Fin 3) :
    positions g (base-shift) i = positions g base i-shift := by
  fin_cases i <;> simp [positions] <;> ring

/-- Each robot visits each node infinitely often in the actual canonical trace. -/
theorem canonicalExecution_per_robot (n : ℕ) (hn : 10 ≤ n) (base : ZMod n) :
    ∀ i : Fin 3, ∀ v : ZMod n, ∀ T : ℕ, ∃ t ≥ T,
      ((canonicalExecution n hn base).conf t i).1.1 = v := by
  let : NeZero n := ⟨by omega⟩
  intro i v T
  let d : ℕ := (positions (legitimateGaps n hn 0) base i-v).val
  let q : ℕ := n*(T+1)+d
  have hq : T+1≤q := by
    have hmul : T+1≤n*(T+1) := by
      simpa only [one_mul] using Nat.mul_le_mul_right (T+1) (show 1≤n by omega)
    dsimp [q]
    omega
  refine ⟨q*3, by omega, ?_⟩
  change (canonicalTrace n hn base (q*3) i).1.1 = v
  rw [canonicalTrace_at_three]
  change positions (legitimateGaps n hn 0) (base-(q : ZMod n)) i = v
  rw [positions_sub]
  have hcast : (q : ZMod n) = positions (legitimateGaps n hn 0) base i-v := by
    dsimp [q, d]
    simp
  rw [hcast]
  abel

def mover (t : ℕ) : Fin 3 := ⟨t%3, Nat.mod_lt t (by decide)⟩

theorem canonicalTrace_injective (n : ℕ) (hn : 10 ≤ n) (base : ZMod n) (t : ℕ) :
    Function.Injective (fun i => (canonicalTrace n hn base t i).1.1) := by
  unfold canonicalTrace
  split_ifs <;> exact positions_injective _ _

theorem canonicalTrace_other_still (n : ℕ) (hn : 10 ≤ n) (base : ZMod n)
    (t : ℕ) (i : Fin 3) (hi : i ≠ mover t) :
    (canonicalTrace n hn base (t+1) i).1.1 = (canonicalTrace n hn base t i).1.1 := by
  rw [canonicalTrace_next]
  by_cases h0 : t%3=0
  · have he : i≠(0 : Fin 3) := by simpa [mover, h0] using hi
    simp only [canonicalTrace, ite_eq_left h0]
    rw [canonicalStep_positions]
    simp [he, configuration]
    rfl
  · by_cases h1 : t%3=1
    · have he : i≠(1 : Fin 3) := by simpa [mover, h1] using hi
      simp only [canonicalTrace, ite_eq_right h0, ite_eq_left h1]
      rw [canonicalStep_positions]
      simp [he, configuration]
      rfl
    · have h2 : t%3=2 := by have := Nat.mod_lt t (by decide : 0<3); omega
      have he : i≠(2 : Fin 3) := by simpa [mover, h2] using hi
      simp only [canonicalTrace, ite_eq_right h0, ite_eq_right h1]
      rw [canonicalStep_positions]
      simp [he, configuration]
      rfl

/-- Actual node and opposite-edge safety hold throughout the infinite trace. -/
theorem canonicalExecution_safety (n : ℕ) (hn : 10 ≤ n) (base : ZMod n) :
    SourceOperational.RoundSafety (canonicalExecution n hn base) := by
  constructor
  · exact canonicalTrace_injective n hn base
  · intro t i j hij hswap
    have hi := hswap.1
    have hj := hswap.2
    change (canonicalTrace n hn base (t+1) i).1.1 =
      (canonicalTrace n hn base t j).1.1 at hi
    change (canonicalTrace n hn base (t+1) j).1.1 =
      (canonicalTrace n hn base t i).1.1 at hj
    by_cases him : i=mover t
    · have hjm : j≠mover t := by intro h; exact hij (him.trans h.symm)
      have hs := canonicalTrace_other_still n hn base t j hjm
      exact hij (canonicalTrace_injective n hn base t (hj.symm.trans hs))
    · have hs := canonicalTrace_other_still n hn base t i him
      exact hij (canonicalTrace_injective n hn base t (hs.symm.trans hi))

/-- A checked successful source-goal execution, for each legitimate canonical
start on every ring of at least ten nodes. This supplies successful-run
reachability, not a uniform all-start/all-scheduler solver witness. -/
theorem canonicalExecution_goal (n : ℕ) (hn : 10 ≤ n) (base : ZMod n) :
    SourceOperational.RoundGoal .exclusivePerpetual (canonicalExecution n hn base) :=
  ⟨canonicalExecution_per_robot n hn base, canonicalExecution_safety n hn base⟩

theorem legitimate_successful_execution (n : ℕ) (hn : 10 ≤ n) (base : ZMod n) :
    ∃ start : Fin 3 → ZMod n, Function.Injective start ∧
      ∃ e : Execution (obliviousRingSystem n 3 .strong) (program.toAlgorithm n .strong),
        e.conf 0=initialConfiguration (obliviousRingSystem n 3 .strong)
          (program.toAlgorithm n .strong) start ∧ IsFSync e.sched ∧ e.sched.Fair ∧
            SourceOperational.RoundGoal .exclusivePerpetual e :=
  ⟨positions (legitimateGaps n hn 0) base, positions_injective _ _,
    canonicalExecution n hn base, canonicalExecution_initial n hn base,
    canonicalExecution_fsync n hn base, canonicalExecution_fair n hn base,
    canonicalExecution_goal n hn base⟩

end MobilityMatters.Variants.ObliviousExploration.CorrectedThree
