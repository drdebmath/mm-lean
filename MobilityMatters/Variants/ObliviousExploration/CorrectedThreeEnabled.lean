module

public import MobilityMatters.Variants.ObliviousExploration.CorrectedThreeCycle

@[expose] public section

/-!
# Enabled robots in the exact corrected three-robot rule table

These are symbolic arithmetic proofs over arbitrary ring sizes and arbitrary
empty gaps. They do not enumerate finite rings or protocols. The endpoint
`some_robot_enabled` rules out a quiescent nonuniform tower-free configuration.
`two_enabled_01` is the principal non-interference case: if two distinct roots
are both enabled, they must be the endpoints of a three-robot block D. Cyclic
rotation gives the other two pairs.

The source's corrected RC5 lets the remaining D endpoint complete the same
physical move after the first endpoint moves; cached nonstay actions therefore
have a promising current-rule invariant. This file does not assume that
invariant or certify a full ASYNC source solver.

**Survey linkage (artifact audit, hub task 335, 21 Nov 2026).** Classification (b), supporting lemma file of the corrected three-robot exclusive perpetual exploration chain. The chain ends in `CorrectedThreeSource.correctedThree_sourceTask`, which is used by `Survey.ObliviousExploration.GeneratedRing.correctedThree_solves` and `exclusive_met`. Those prove `Survey.ObliviousExploration.GeneratedRingUpper.berard_generated`, i.e. record `oblivious-exploration/ring-exclusive-perpetual/result/Berard2016Formal` (`Claims.oblivious_exploration.obligation_Berard2016Formal_ring_exclusive_perpetual_1`), and `blin_generated`, i.e. record `.../result/Blin2010Exclusive` (`obligation_Blin2010Exclusive_ring_exclusive_perpetual_0`). They are also the non-vacuity witness of the Blin lower-bound rows in `GeneratedRing`. It is imported by `CorrectedThreeInterference` and `CorrectedThreeTask`.
-/

namespace MobilityMatters.Variants.ObliviousExploration.CorrectedThree

open MobilityMatters.Assemble.GraphRobots

def MovingGuard (n a b c : ℕ) : Prop :=
  (a=0 ∧ b=2 ∧ c=n-5) ∨
  ((a=1 ∧ b=n-6 ∧ c=2) ∨ (a=3 ∧ b=0 ∧ c=n-6) ∨
    (4≤a ∧ b=0 ∧ a<c) ∨ (0<a ∧ a<c ∧ c<b ∧ ¬(a=1 ∧ c=2))) ∨
  (0<a ∧ a=c ∧ a≠b) ∨
  ((a=0 ∧ b=0 ∧ c=n-3) ∨ (a=0 ∧ b=1 ∧ c=n-4))

theorem maximalRule_ne_stay_iff {n a b c : ℕ} (hn : 10 ≤ n) :
    maximalRule n a b c ≠ .stay ↔ MovingGuard n a b c := by
  have hsmall : ¬ n<10 := by omega
  by_cases hL : a=0 ∧ b=2 ∧ c=n-5
  · have hcmd : maximalRule n a b c=.backward := by
      simp only [maximalRule, ite_eq_right hsmall, ite_eq_left hL]
    rw [hcmd]
    exact iff_of_true (by decide) (Or.inl hL)
  · by_cases hf : (a=1 ∧ b=n-6 ∧ c=2) ∨ (a=3 ∧ b=0 ∧ c=n-6) ∨
        (4≤a ∧ b=0 ∧ a<c) ∨ (0<a ∧ a<c ∧ c<b ∧ ¬(a=1 ∧ c=2))
    · have hcmd : maximalRule n a b c=.forward := by
        simp only [maximalRule, ite_eq_right hsmall, ite_eq_right hL, ite_eq_left hf]
      rw [hcmd]
      exact iff_of_true (by decide) (Or.inr (Or.inl hf))
    · by_cases hs : 0<a ∧ a=c ∧ a≠b
      · have hcmd : maximalRule n a b c=.forward := by
          simp only [maximalRule, ite_eq_right hsmall, ite_eq_right hL,
            ite_eq_right hf, ite_eq_left hs]
        rw [hcmd]
        exact iff_of_true (by decide) (Or.inr (Or.inr (Or.inl hs)))
      · by_cases hb : (a=0 ∧ b=0 ∧ c=n-3) ∨ (a=0 ∧ b=1 ∧ c=n-4)
        · have hcmd : maximalRule n a b c=.backward := by
            simp only [maximalRule, ite_eq_right hsmall, ite_eq_right hL,
              ite_eq_right hf, ite_eq_right hs, ite_eq_left hb]
          rw [hcmd]
          exact iff_of_true (by decide) (Or.inr (Or.inr (Or.inr hb)))
        · have hcmd : maximalRule n a b c=.stay := by
            simp only [maximalRule, ite_eq_right hsmall, ite_eq_right hL,
              ite_eq_right hf, ite_eq_right hs, ite_eq_right hb]
          rw [hcmd]
          constructor
          · intro h
            exact (h rfl).elim
          · intro h
            rcases h with h|h|h|h
            · exact (hL h).elim
            · exact (hf h).elim
            · exact (hs h).elim
            · exact (hb h).elim

theorem maximalRule_eq_stay_iff {n a b c : ℕ} (hn : 10 ≤ n) :
    maximalRule n a b c = .stay ↔ ¬ MovingGuard n a b c := by
  simpa only [not_not] using not_congr (maximalRule_ne_stay_iff (a:=a) (b:=b) (c:=c) hn)

@[simp] theorem flipStep_eq_stay_iff (a : RingStep) : flipStep a = .stay ↔ a = .stay := by
  cases a <;> simp [flipStep]

@[simp] theorem flipStep_ne_stay_iff (a : RingStep) : flipStep a ≠ .stay ↔ a ≠ .stay := by
  simp

/-- Reversing a rooted reading does not change whether that robot is enabled. -/
theorem orientedRule_reverse_enabled (n a b c : ℕ) :
    orientedRule n a b c = .stay ↔ orientedRule n c b a = .stay := by
  by_cases hac : a≤c
  · by_cases hca : c≤a
    · have he : a=c := by omega
      simp [he]
    · simp [orientedRule, hac, hca]
  · have hca : c≤a := by omega
    simp [orientedRule, hac, hca]

def AllStopped (n a b c : ℕ) : Prop :=
  orientedRule n a b c=.stay ∧ orientedRule n b c a=.stay ∧ orientedRule n c a b=.stay

theorem AllStopped.rotate {n a b c : ℕ} (h : AllStopped n a b c) :
    AllStopped n b c a := ⟨h.2.1,h.2.2,h.1⟩

theorem AllStopped.reverse {n a b c : ℕ} (h : AllStopped n a b c) :
    AllStopped n c b a :=
  ⟨(orientedRule_reverse_enabled n a b c).mp h.1,
    (orientedRule_reverse_enabled n c a b).mp h.2.2,
    (orientedRule_reverse_enabled n b c a).mp h.2.1⟩

theorem AllStopped.no_guard {n a b c : ℕ} (h : AllStopped n a b c)
    (hn : 10≤n) (hac : a≤c) : ¬MovingGuard n a b c :=
  (maximalRule_eq_stay_iff hn).mp (by
    simpa only [orientedRule, ite_eq_left hac] using h.1)

/-- Structural source classification for sorted gaps. Repeated nonzero gaps
enable RC2. Distinct gaps enable exactly one of RC1, RC3, RL1--RL3 or RC5;
two zero gaps enable RC4. No ring sizes or protocols are enumerated. -/
theorem all_stopped_sorted_uniform {n a b c : ℕ} (hn : 10≤n) (ht : a+b+c+3=n)
    (hab : a≤b) (hbc : b≤c) (hs : AllStopped n a b c) : a=b ∧ b=c := by
  by_cases heab : a=b
  · by_cases hebc : b=c
    · exact ⟨heab,hebc⟩
    · by_cases ha : a=0
      · exfalso
        apply hs.no_guard hn (by omega)
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, by omega, by omega⟩)))
      · exfalso
        apply hs.rotate.no_guard hn (by omega)
        exact Or.inr (Or.inr (Or.inl ⟨by omega, heab.symm, by omega⟩))
  · by_cases hebc : b=c
    · exfalso
      apply hs.rotate.rotate.no_guard hn (by omega)
      exact Or.inr (Or.inr (Or.inl ⟨by omega, hebc.symm, by omega⟩))
    · by_cases ha : a=0
      · by_cases hb1 : b=1
        · exfalso
          apply hs.no_guard hn (by omega)
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ha,hb1,by omega⟩)))
        · by_cases hb2 : b=2
          · exfalso
            apply hs.no_guard hn (by omega)
            exact Or.inl ⟨ha,hb2,by omega⟩
          · by_cases hb3 : b=3
            · exfalso
              apply hs.rotate.rotate.reverse.no_guard hn (by omega)
              exact Or.inr (Or.inl (Or.inr (Or.inl ⟨hb3,ha,by omega⟩)))
            · exfalso
              apply hs.rotate.rotate.reverse.no_guard hn (by omega)
              exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨by omega,ha,by omega⟩))))
      · by_cases hsmall : a=1 ∧ b=2
        · exfalso
          apply hs.rotate.reverse.no_guard hn hab
          exact Or.inr (Or.inl (Or.inl ⟨hsmall.1,by omega,hsmall.2⟩))
        · exfalso
          apply hs.rotate.reverse.no_guard hn hab
          exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
            ⟨by omega,by omega,by omega,hsmall⟩))))

/-- If every robot is stopped by the actual table, all three gaps are equal.
Rotation and reflection reduce the proof to the structural sorted-gap cases. -/
theorem all_stopped_uniform {n a b c : ℕ} (hn : 10 ≤ n) (ht : a+b+c+3=n)
    (h0 : orientedRule n a b c = .stay)
    (h1 : orientedRule n b c a = .stay)
    (h2 : orientedRule n c a b = .stay) : a=b ∧ b=c := by
  have hs : AllStopped n a b c := ⟨h0,h1,h2⟩
  by_cases hab : a≤b
  · by_cases hbc : b≤c
    · exact all_stopped_sorted_uniform hn ht hab hbc hs
    · by_cases hac : a≤c
      · have hh := all_stopped_sorted_uniform hn (by omega : a+c+b+3=n)
          hac (by omega) hs.rotate.reverse
        omega
      · have hh := all_stopped_sorted_uniform hn (by omega : c+a+b+3=n)
          (by omega) hab hs.rotate.rotate
        omega
  · by_cases hac : a≤c
    · have hh := all_stopped_sorted_uniform hn (by omega : b+a+c+3=n)
        (by omega) hac hs.reverse.rotate
      omega
    · by_cases hbc : b≤c
      · have hh := all_stopped_sorted_uniform hn (by omega : b+c+a+3=n)
          hbc (by omega) hs.rotate
        omega
      · have hh := all_stopped_sorted_uniform hn (by omega : c+b+a+3=n)
          (by omega) (by omega) hs.reverse
        omega

/-- A ring whose size is not divisible by three has a physically enabled robot
in every three-robot exclusive shape. This is the source progress precondition,
derived from the native program's actual table rather than assumed fairness. -/
theorem some_robot_enabled {n : ℕ} (hn : 10 ≤ n) (hdiv : ¬3∣n) (g : Gaps n) :
    ∃ i : Fin 3, compute n (reading (rootedGaps g i)) ≠ .stay := by
  by_contra hnone
  have hs : ∀ i : Fin 3, compute n (reading (rootedGaps g i)) = .stay := by
    simpa only [not_exists, not_not] using hnone
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  simp only [compute_reading] at h0 h1 h2
  change orientedRule n g.first g.middle g.last = .stay at h0
  change orientedRule n g.middle g.last g.first = .stay at h1
  change orientedRule n g.last g.first g.middle = .stay at h2
  obtain ⟨hab, hbc⟩ := all_stopped_uniform hn g.total h0 h1 h2
  apply hdiv
  refine ⟨g.first+1, ?_⟩
  have := g.total
  omega

theorem movingGuard_flat (n a b c : ℕ) : MovingGuard n a b c ↔
    (a=0 ∧ b=2 ∧ c=n-5) ∨ (a=1 ∧ b=n-6 ∧ c=2) ∨
    (a=3 ∧ b=0 ∧ c=n-6) ∨ (4≤a ∧ b=0 ∧ a<c) ∨
    (0<a ∧ a<c ∧ c<b ∧ ¬(a=1 ∧ c=2)) ∨ (0<a ∧ a=c ∧ a≠b) ∨
    (a=0 ∧ b=0 ∧ c=n-3) ∨ (a=0 ∧ b=1 ∧ c=n-4) := by
  simp only [MovingGuard, or_assoc]

private theorem guards_cyclic_incompatible {n a b c : ℕ} (hn : 10≤n) (ht : a+b+c+3=n)
    (h0 : MovingGuard n a b c) (h1 : MovingGuard n b c a) : False := by
  rw [movingGuard_flat] at h0 h1
  rcases h0 with h0|h0|h0|h0|h0|h0|h0|h0 <;>
    rcases h1 with h1|h1|h1|h1|h1|h1|h1|h1 <;> omega

private theorem guards_swap_incompatible {n a b c : ℕ} (hn : 10≤n) (ht : a+b+c+3=n)
    (h0 : MovingGuard n a b c) (h1 : MovingGuard n a c b) : False := by
  rw [movingGuard_flat] at h0 h1
  rcases h0 with h0|h0|h0|h0|h0|h0|h0|h0 <;>
    rcases h1 with h1|h1|h1|h1|h1|h1|h1|h1 <;> omega

private theorem guards_common_last {n a b c : ℕ} (hn : 10≤n) (ht : a+b+c+3=n)
    (h0 : MovingGuard n c b a) (h1 : MovingGuard n b c a) : b=0 ∧ c=0 := by
  rw [movingGuard_flat] at h0 h1
  rcases h0 with h0|h0|h0|h0|h0|h0|h0|h0 <;>
    rcases h1 with h1|h1|h1|h1|h1|h1|h1|h1 <;> omega

/-- Two enabled consecutive roots force the D configuration: the middle and
last gaps are zero, and these roots are the endpoints of the robot block. -/
theorem two_enabled_01 {n a b c : ℕ} (hn : 10 ≤ n) (ht : a+b+c+3=n)
    (h0 : orientedRule n a b c ≠ .stay)
    (h1 : orientedRule n b c a ≠ .stay) : b=0 ∧ c=0 := by
  by_cases hac : a≤c
  · by_cases hba : b≤a
    · simp only [orientedRule, ite_eq_left hac, ite_eq_left hba] at h0 h1
      exact (guards_cyclic_incompatible hn ht
        ((maximalRule_ne_stay_iff hn).mp h0) ((maximalRule_ne_stay_iff hn).mp h1)).elim
    · simp only [orientedRule, ite_eq_left hac, ite_eq_right hba, flipStep_ne_stay_iff]
        at h0 h1
      exact (guards_swap_incompatible hn ht
        ((maximalRule_ne_stay_iff hn).mp h0) ((maximalRule_ne_stay_iff hn).mp h1)).elim
  · by_cases hba : b≤a
    · simp only [orientedRule, ite_eq_right hac, ite_eq_left hba, flipStep_ne_stay_iff]
        at h0 h1
      exact guards_common_last hn ht
        ((maximalRule_ne_stay_iff hn).mp h0) ((maximalRule_ne_stay_iff hn).mp h1)
    · simp only [orientedRule, ite_eq_right hac, ite_eq_right hba, flipStep_ne_stay_iff]
        at h0 h1
      exact (guards_cyclic_incompatible hn (by omega : a+c+b+3=n)
        ((maximalRule_ne_stay_iff hn).mp h1) ((maximalRule_ne_stay_iff hn).mp h0)).elim

theorem two_enabled_12 {n a b c : ℕ} (hn : 10 ≤ n) (ht : a+b+c+3=n)
    (h1 : orientedRule n b c a ≠ .stay)
    (h2 : orientedRule n c a b ≠ .stay) : c=0 ∧ a=0 := by
  exact two_enabled_01 hn (by omega) h1 h2

theorem two_enabled_02 {n a b c : ℕ} (hn : 10 ≤ n) (ht : a+b+c+3=n)
    (h0 : orientedRule n a b c ≠ .stay)
    (h2 : orientedRule n c a b ≠ .stay) : a=0 ∧ b=0 := by
  exact two_enabled_01 hn (by omega) h2 h0

end MobilityMatters.Variants.ObliviousExploration.CorrectedThree
