module

public import MobilityMatters.Variants.ObliviousExploration.CorrectedThree

@[expose] public section

/-!
# Progress from the actual corrected three-robot rule table

The sorted empty gaps are `a ≤ b ≤ c`. On the lower convergence classes of
Bérard et al. Section 7.4, the integer `2*a+b` decreases at every fresh nonstay
move. The special classes D (three consecutive robots) and E (one free node
between the pair and the isolated robot) are assigned larger ranks. This gives
one rank for every nonlegitimate fresh move of the exact corrected table.

The endpoint `orientedRule_descent` proves this fact for the actual rule function,
not a supplied convergence relation. It is a source progress lemma, not by
itself an ASYNC success theorem. The native reading/position bridge, the
pending-action non-interference invariant, fairness and perpetual coverage of
the legitimate cycle are supplied by the other `CorrectedThree*` files and
composed in `CorrectedThreeSource`.

**Survey linkage (artifact audit, hub task 336, 21 Nov 2026).** Classification (b), supporting lemma file of the corrected three-robot exclusive perpetual exploration chain. The chain ends in `CorrectedThreeSource.correctedThree_sourceTask`, which is used by `Survey.ObliviousExploration.GeneratedRing.correctedThree_solves` and `exclusive_met`. Those prove `Survey.ObliviousExploration.GeneratedRingUpper.berard_generated`, i.e. record `oblivious-exploration/ring-exclusive-perpetual/result/Berard2016Formal` (`Claims.oblivious_exploration.obligation_Berard2016Formal_ring_exclusive_perpetual_1`), and `blin_generated`, i.e. record `.../result/Blin2010Exclusive` (`obligation_Blin2010Exclusive_ring_exclusive_perpetual_0`). It is imported by `CorrectedThreeCycle`.
-/

namespace MobilityMatters.Variants.ObliviousExploration.CorrectedThree

open MobilityMatters.Assemble.GraphRobots

/-- The smallest empty gap, invariant under the ring's rotations/reflections. -/
def leastGap (a b c : ℕ) : ℕ := min a (min b c)

/-- The sum of the two smallest empty gaps. -/
def pairMin (a b c : ℕ) : ℕ := min (a+b) (min (a+c) (b+c))

/-- The source's three legitimate configuration classes, independent of which
robot roots the triple or which orientation is used. The ring-size assumption
in the progress theorem guarantees the third gap is large enough. -/
def Legitimate (a b c : ℕ) : Prop :=
  (leastGap a b c = 0 ∧ (pairMin a b c = 2 ∨ pairMin a b c = 3)) ∨
    (leastGap a b c = 1 ∧ pairMin a b c = 3)

/-- D and E have exceptional outward moves; all other convergence states use
the lower rank, which equals twice the smallest gap plus the middle gap. -/
def convergenceRank (n a b c : ℕ) : ℕ :=
  if leastGap a b c = 0 ∧ pairMin a b c = 0 then n+2
  else if leastGap a b c = 0 ∧ pairMin a b c = 1 then n+1
  else pairMin a b c + leastGap a b c

/-- `leastGap` is unchanged when the gap triple `(a, b, c)` is reversed to `(c, b, a)`, i.e. under reflecting the ring. -/
theorem leastGap_reverse (a b c : ℕ) : leastGap a b c = leastGap c b a := by
  unfold leastGap
  omega

/-- `pairMin` is unchanged when the gap triple `(a, b, c)` is reversed to `(c, b, a)`: the sum of the two smallest gaps is reflection invariant. -/
theorem pairMin_reverse (a b c : ℕ) : pairMin a b c = pairMin c b a := by
  unfold pairMin
  omega

/-- Legitimacy is invariant under reversing the gap triple: `Legitimate a b c` holds iff `Legitimate c b a` does. -/
theorem legitimate_reverse (a b c : ℕ) : Legitimate a b c ↔ Legitimate c b a := by
  unfold Legitimate
  rw [leastGap_reverse a b c, pairMin_reverse a b c]

/-- The convergence rank for ring size `n` is invariant under reversing the gap triple `(a, b, c)` to `(c, b, a)`. -/
theorem convergenceRank_reverse (n a b c : ℕ) :
    convergenceRank n a b c = convergenceRank n c b a := by
  unfold convergenceRank
  rw [leastGap_reverse a b c, pairMin_reverse a b c]

/-- The source's physical one-node move changes the two incident empty gaps.
The middle gap is unchanged. Actual enabled source moves have enough free
space; no assertion about an arbitrary malformed move is made here. -/
def afterRank (n a b c : ℕ) : RingStep → ℕ
  | .stay => convergenceRank n a b c
  | .forward => convergenceRank n (a-1) b (c+1)
  | .backward => convergenceRank n (a+1) b (c-1)

/-- Reflecting the ring swaps the outer gaps and flips the command: the rank after the flipped command `flipStep cmd` on `(a, b, c)` equals the rank after `cmd` on `(c, b, a)`. -/
theorem afterRank_reverse (n a b c : ℕ) (cmd : RingStep) :
    afterRank n a b c (flipStep cmd) = afterRank n c b a cmd := by
  cases cmd <;> simp only [flipStep, afterRank]
  · exact convergenceRank_reverse n a b c
  · exact convergenceRank_reverse n (a+1) b (c-1)
  · exact convergenceRank_reverse n (a-1) b (c+1)

/-- RC1: an isolated robot approaches the pair across the shorter empty gap. -/
theorem descent_RC1 {n a c : ℕ} (hn : 10 ≤ n) (ht : a+c+3=n)
    (ha : 4 ≤ a) (hc : a < c) :
    convergenceRank n (a-1) 0 (c+1) < convergenceRank n a 0 c := by
  unfold convergenceRank
  split_ifs <;> unfold leastGap pairMin at * <;> omega

/-- RC3: the smallest adjacent gap shrinks and the next-smallest grows. -/
theorem descent_RC3 {n a b c : ℕ} (hn : 10 ≤ n) (ht : a+b+c+3=n)
    (ha : 0 < a) (hac : a < c) (hcb : c < b) :
    convergenceRank n (a-1) b (c+1) < convergenceRank n a b c := by
  unfold convergenceRank
  split_ifs <;> unfold leastGap pairMin at * <;> omega

/-- RC2: moving either way from the axis of a nonuniform symmetric triple
decreases the same orientation-independent rank. -/
theorem descent_RC2 {n a b : ℕ} (hn : 10 ≤ n) (ht : a+b+a+3=n)
    (ha : 0 < a) (_hab : a ≠ b) :
    convergenceRank n (a-1) b (a+1) < convergenceRank n a b a := by
  unfold convergenceRank
  split_ifs <;> unfold leastGap pairMin at * <;> omega

/-- RC4: moving one endpoint of a three-robot block creates E. -/
theorem descent_RC4 {n c : ℕ} (hn : 10 ≤ n) (ht : c+3=n) :
    convergenceRank n 1 0 (c-1) < convergenceRank n 0 0 c := by
  unfold convergenceRank
  split_ifs <;> unfold leastGap pairMin at * <;> omega

/-- Corrected RC5: the paired robot's outward move creates a lower B state. -/
theorem descent_RC5 {n c : ℕ} (hn : 10 ≤ n) (ht : c+4=n) :
    convergenceRank n 1 1 (c-1) < convergenceRank n 0 1 c := by
  unfold convergenceRank
  split_ifs <;> unfold leastGap pairMin at * <;> omega

/-- Every nonstay command of the corrected maximal-reading table decreases
the rank before a legitimate state is reached. All branch conditions are
derived from `maximalRule` itself. -/
theorem maximalRule_descent {n a b c : ℕ} (hn : 10 ≤ n) (ht : a+b+c+3=n)
    (hl : ¬ Legitimate a b c) (hm : maximalRule n a b c ≠ .stay) :
    afterRank n a b c (maximalRule n a b c) < convergenceRank n a b c := by
  have hsmall : ¬ n < 10 := by omega
  by_cases hL1 : a = 0 ∧ b = 2 ∧ c = n-5
  · exfalso
    apply hl
    unfold Legitimate leastGap pairMin
    omega
  · by_cases hf : (a=1 ∧ b=n-6 ∧ c=2) ∨ (a=3 ∧ b=0 ∧ c=n-6) ∨
        (4≤a ∧ b=0 ∧ a<c) ∨ (0<a ∧ a<c ∧ c<b ∧ ¬ (a=1 ∧ c=2))
    · have hcmd : maximalRule n a b c = .forward := by
        simp only [maximalRule, ite_eq_right hsmall, ite_eq_right hL1, ite_eq_left hf]
      rw [hcmd]
      change convergenceRank n (a-1) b (c+1) < convergenceRank n a b c
      rcases hf with hL2 | hL3 | hC1 | hC3
      · exfalso
        apply hl
        unfold Legitimate leastGap pairMin
        omega
      · exfalso
        apply hl
        unfold Legitimate leastGap pairMin
        omega
      · obtain ⟨ha, hb, hc⟩ := hC1
        subst b
        exact descent_RC1 hn (by omega) ha hc
      · exact descent_RC3 hn ht hC3.1 hC3.2.1 hC3.2.2.1
    · by_cases hs : 0<a ∧ a=c ∧ a≠b
      · have hcmd : maximalRule n a b c = .forward := by
          simp only [maximalRule, ite_eq_right hsmall, ite_eq_right hL1,
            ite_eq_right hf, ite_eq_left hs]
        rw [hcmd]
        obtain ⟨ha, hac, hab⟩ := hs
        subst c
        exact descent_RC2 hn ht ha hab
      · by_cases hb : (a=0 ∧ b=0 ∧ c=n-3) ∨ (a=0 ∧ b=1 ∧ c=n-4)
        · have hcmd : maximalRule n a b c = .backward := by
            simp only [maximalRule, ite_eq_right hsmall, ite_eq_right hL1,
              ite_eq_right hf, ite_eq_right hs, ite_eq_left hb]
          rw [hcmd]
          rcases hb with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
          · subst a
            subst b
            exact descent_RC4 hn (by omega)
          · subst a
            subst b
            exact descent_RC5 hn (by omega)
        · exact (hm (by simp only [maximalRule, ite_eq_right hsmall, ite_eq_right hL1,
            ite_eq_right hf, ite_eq_right hs, ite_eq_right hb])).elim

/-- The actual orientation-independent native rule decreases a well-founded
natural rank at every fresh nonlegitimate nonstay move. No assumed progress
certificate appears in the statement. -/
theorem orientedRule_descent {n a b c : ℕ} (hn : 10 ≤ n) (ht : a+b+c+3=n)
    (hl : ¬ Legitimate a b c) (hm : orientedRule n a b c ≠ .stay) :
    afterRank n a b c (orientedRule n a b c) < convergenceRank n a b c := by
  by_cases hac : a ≤ c
  · simp only [orientedRule, ite_eq_left hac] at hm ⊢
    exact maximalRule_descent hn ht hl hm
  · have hrev : ¬ Legitimate c b a := fun h => hl ((legitimate_reverse a b c).mpr h)
    have hmove : maximalRule n c b a ≠ .stay := by
      intro h
      simp [orientedRule, hac, h, flipStep] at hm
    simp only [orientedRule, ite_eq_right hac, afterRank_reverse]
    rw [convergenceRank_reverse n a b c]
    exact maximalRule_descent hn (by omega) hrev hmove

end MobilityMatters.Variants.ObliviousExploration.CorrectedThree
