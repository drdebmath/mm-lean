module

public import MobilityMatters.Variants.ObliviousExploration.CorrectedThreePending
public import MobilityMatters.Survey.ObliviousExploration.RingBatchFairness

@[expose] public section

/-!
# Simultaneous physical updates of the corrected three-robot algorithm

Every nonstay command is a command of the actual program in some current
local frame. The three updates are sequentialized only in the proof: the
endpoint is the simultaneous map from the common old positions. Pending
commands of robots that physically stay are retained through the update.

**Survey linkage (artifact audit, hub task 335, 21 Nov 2026).** Classification (b), supporting lemma file of the corrected three-robot exclusive perpetual exploration chain. The chain ends in `CorrectedThreeSource.correctedThree_sourceTask`, which is used by `Survey.ObliviousExploration.GeneratedRing.correctedThree_solves` and `exclusive_met`. Those prove `Survey.ObliviousExploration.GeneratedRingUpper.berard_generated`, i.e. record `oblivious-exploration/ring-exclusive-perpetual/result/Berard2016Formal` (`Claims.oblivious_exploration.obligation_Berard2016Formal_ring_exclusive_perpetual_1`), and `blin_generated`, i.e. record `.../result/Blin2010Exclusive` (`obligation_Blin2010Exclusive_ring_exclusive_perpetual_0`). They are also the non-vacuity witness of the Blin lower-bound rows in `GeneratedRing`. It is imported by `CorrectedThreeBatchInvariant`.
-/

namespace MobilityMatters.Variants.ObliviousExploration.CorrectedThree

open Classical MobilityMatters.Common MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ObliviousExploration

def PhysicalEligible {n : ℕ} (g : Gaps n) (i : Fin 3) (cmd : RingStep) : Prop :=
  cmd ≠ .stay → ∃ frame : Bool, cmd = framedCommand g i frame

def PhysicalBatchEligible {n : ℕ} (g : Gaps n) (cmds : Fin 3 → RingStep) : Prop :=
  ∀ i, PhysicalEligible g i (cmds i)

theorem eligible_free {n : ℕ} (hn : 10 ≤ n) (g : Gaps n) (i : Fin 3)
    (cmd : RingStep) (hc : PhysicalEligible g i cmd) :
    FreeDirection (rootedGaps g i) cmd := by
  by_cases hs : cmd = .stay
  · rw [hs]
    trivial
  · obtain ⟨frame, rfl⟩ := hc hs
    exact framedCommand_free hn g i frame

def updateGaps {n : ℕ} (hn : 10 ≤ n) (g : Gaps n) (i : Fin 3)
    (cmd : RingStep) (hc : PhysicalEligible g i cmd) : Gaps n :=
  nextGaps g i cmd (eligible_free hn g i cmd hc)

theorem updateGaps_stay {n : ℕ} (hn : 10 ≤ n) (g : Gaps n) (i : Fin 3)
    (hc : PhysicalEligible g i .stay) : updateGaps hn g i .stay hc = g := by
  apply Gaps.ext <;> rfl

theorem nextBase_stay {n : ℕ} (base : ZMod n) (i : Fin 3) :
    nextBase base i .stay = base := by
  simp [nextBase]

theorem positions_updateGaps {n : ℕ} (hn : 10 ≤ n) (g : Gaps n)
    (base : ZMod n) (i : Fin 3) (cmd : RingStep)
    (hc : PhysicalEligible g i cmd) :
    positions (updateGaps hn g i cmd hc) (nextBase base i cmd) =
      fun j => if j=i then RingAsyncBatches.applyCommand (positions g base i) true cmd
        else positions g base j := by
  exact positions_nextGaps g base i cmd (eligible_free hn g i cmd hc)

/-- Only commands belonging to different robots need noninterference. -/
theorem eligible_after_other {n : ℕ} (hn : 10 ≤ n) (g : Gaps n)
    (i j : Fin 3) (hij : i ≠ j) (ci cj : RingStep)
    (hi : PhysicalEligible g i ci) (hj : PhysicalEligible g j cj) :
    PhysicalEligible (updateGaps hn g j cj hj) i ci := by
  intro hci
  obtain ⟨fi, hfi⟩ := hi hci
  by_cases hcj : cj = .stay
  · subst cj
    rw [updateGaps_stay]
    exact ⟨fi,hfi⟩
  · obtain ⟨fj,hfj⟩ := hj hcj
    subst ci
    subst cj
    refine ⟨fi, ?_⟩
    exact (framed_noninterference hn g i j hij fi fj fi hci hcj).symm

/-- A physically stationary robot retains every pending nonstay promise,
including the latent command of a pending Compute. -/
theorem eligible_after_if_stay {n : ℕ} (hn : 10 ≤ n) (g : Gaps n)
    (cmds : Fin 3 → RingStep) (i j : Fin 3) (ci : RingStep)
    (hi : PhysicalEligible g i ci) (hj : PhysicalEligible g j (cmds j))
    (hs : cmds i = .stay) :
    PhysicalEligible (updateGaps hn g j (cmds j) hj) i ci := by
  by_cases hij : i=j
  · subst j
    simp only [hs, updateGaps_stay]
    exact hi
  · exact eligible_after_other hn g i j hij ci (cmds j) hi hj

/-- Every nonstay target was empty in the common prestate. This explicitly
excludes opposite-edge exchanges, independently of final node injectivity. -/
theorem eligible_target_empty {n : ℕ} (hn : 10 ≤ n) (g : Gaps n)
    (base : ZMod n) (i : Fin 3) (cmd : RingStep)
    (hc : PhysicalEligible g i cmd) (hm : cmd ≠ .stay) :
    ∀ j, RingAsyncBatches.applyCommand (positions g base i) true cmd ≠ positions g base j := by
  intro j he
  by_cases hji : j=i
  · subst j
    exact RingAsyncBatches.applyCommand_ne_self (by omega : 3≤n) _ true cmd hm he
  · have hp := positions_updateGaps hn g base i cmd hc
    have hpi := (congrFun hp i).trans (ite_eq_left (show i=i from rfl))
    have hpj := (congrFun hp j).trans (ite_eq_right hji)
    have hij : i=j := positions_injective (updateGaps hn g i cmd hc)
      (nextBase base i cmd) (hpi.trans (he.trans hpj.symm))
    exact hji hij.symm

/-- An actual simultaneous map has genuine gap/base coordinates. All pending
nonstay commands of robots that stay physically remain valid afterward. -/
theorem simultaneous_geometry {n : ℕ} (hn : 10 ≤ n) (g : Gaps n)
    (base : ZMod n) (cmds : Fin 3 → RingStep) (hc : PhysicalBatchEligible g cmds) :
    ∃ (h : Gaps n) (next : ZMod n),
      positions h next = (fun i => RingAsyncBatches.applyCommand
        (positions g base i) true (cmds i)) ∧
      (∀ i ci, PhysicalEligible g i ci → cmds i = .stay → PhysicalEligible h i ci) ∧
      (∀ i, cmds i ≠ .stay → ∀ j,
        RingAsyncBatches.applyCommand (positions g base i) true (cmds i) ≠ positions g base j) := by
  let g0 := updateGaps hn g 0 (cmds 0) (hc 0)
  let b0 := nextBase base 0 (cmds 0)
  have h1 : PhysicalEligible g0 1 (cmds 1) :=
    eligible_after_other hn g 1 0 (by decide) (cmds 1) (cmds 0) (hc 1) (hc 0)
  have h2 : PhysicalEligible g0 2 (cmds 2) :=
    eligible_after_other hn g 2 0 (by decide) (cmds 2) (cmds 0) (hc 2) (hc 0)
  let g1 := updateGaps hn g0 1 (cmds 1) h1
  let b1 := nextBase b0 1 (cmds 1)
  have h2' : PhysicalEligible g1 2 (cmds 2) :=
    eligible_after_other hn g0 2 1 (by decide) (cmds 2) (cmds 1) h2 h1
  let g2 := updateGaps hn g1 2 (cmds 2) h2'
  let b2 := nextBase b1 2 (cmds 2)
  have p0 : positions g0 b0 = _ := positions_updateGaps hn g base 0 (cmds 0) (hc 0)
  have p1 : positions g1 b1 = _ := positions_updateGaps hn g0 b0 1 (cmds 1) h1
  have p2 : positions g2 b2 = _ := positions_updateGaps hn g1 b1 2 (cmds 2) h2'
  refine ⟨g2,b2,?_,?_,?_⟩
  · funext i
    fin_cases i <;> simp only [p2,p1,p0] <;> simp
  · intro i ci hi hs
    have hi0 : PhysicalEligible g0 i ci :=
      eligible_after_if_stay hn g cmds i 0 ci hi (hc 0) hs
    have hi1 : PhysicalEligible g1 i ci :=
      eligible_after_if_stay hn g0 cmds i 1 ci hi0 h1 hs
    exact eligible_after_if_stay hn g1 cmds i 2 ci hi1 h2' hs
  · intro i hm
    exact eligible_target_empty hn g base i (cmds i) (hc i) hm

theorem simultaneous_exclusive {n : ℕ} (hn : 10 ≤ n) (g : Gaps n)
    (base : ZMod n) (cmds : Fin 3 → RingStep) (hc : PhysicalBatchEligible g cmds) :
    Function.Injective (fun i => RingAsyncBatches.applyCommand
      (positions g base i) true (cmds i)) := by
  obtain ⟨h,next,hpos,_⟩ := simultaneous_geometry hn g base cmds hc
  rw [← hpos]
  exact positions_injective h next

theorem simultaneous_no_exchange {n : ℕ} (hn : 10 ≤ n) (g : Gaps n)
    (base : ZMod n) (cmds : Fin 3 → RingStep) (hc : PhysicalBatchEligible g cmds)
    (i j : Fin 3) (hij : i≠j) :
    ¬ (RingAsyncBatches.applyCommand (positions g base i) true (cmds i) = positions g base j ∧
      RingAsyncBatches.applyCommand (positions g base j) true (cmds j) = positions g base i) := by
  rintro ⟨hi,_hj⟩
  by_cases hs : cmds i=.stay
  · have he : positions g base i=positions g base j := by
      simpa only [hs,RingAsyncBatches.applyCommand] using hi
    exact hij (positions_injective g base he)
  · exact eligible_target_empty hn g base i (cmds i) (hc i) hs j hi


def afterLegitimate (a b c : ℕ) : RingStep → Prop
  | .stay => Legitimate a b c
  | .forward => Legitimate (a-1) b (c+1)
  | .backward => Legitimate (a+1) b (c-1)

theorem afterLegitimate_reverse (a b c : ℕ) (cmd : RingStep) :
    afterLegitimate a b c (flipStep cmd) ↔ afterLegitimate c b a cmd := by
  cases cmd <;> simp only [flipStep,afterLegitimate]
  · exact legitimate_reverse a b c
  · exact legitimate_reverse (a+1) b (c-1)
  · exact legitimate_reverse (a-1) b (c+1)

theorem maximalRule_legitimate {n a b c : ℕ} (hn : 10≤n) (ht : a+b+c+3=n)
    (hl : Legitimate a b c) : afterLegitimate a b c (maximalRule n a b c) := by
  have hsmall : ¬n<10 := by omega
  by_cases hL1 : a=0 ∧ b=2 ∧ c=n-5
  · simp only [maximalRule,ite_eq_right hsmall,ite_eq_left hL1,afterLegitimate]
    obtain ⟨ha,hb,hc⟩ := hL1
    unfold Legitimate leastGap pairMin
    omega
  · by_cases hf : (a=1 ∧ b=n-6 ∧ c=2) ∨ (a=3 ∧ b=0 ∧ c=n-6) ∨
        (4≤a ∧ b=0 ∧ a<c) ∨ (0<a ∧ a<c ∧ c<b ∧ ¬(a=1 ∧ c=2))
    · simp only [maximalRule,ite_eq_right hsmall,ite_eq_right hL1,ite_eq_left hf,afterLegitimate]
      rcases hf with hL2|hL3|hC1|hC3
      · unfold Legitimate leastGap pairMin
        omega
      · unfold Legitimate leastGap pairMin
        omega
      · clear hL1
        unfold Legitimate leastGap pairMin at hl
        omega
      · clear hL1
        unfold Legitimate leastGap pairMin at hl
        omega
    · by_cases hs : 0<a ∧ a=c ∧ a≠b
      · clear hL1 hf
        unfold Legitimate leastGap pairMin at hl
        omega
      · by_cases hb : (a=0 ∧ b=0 ∧ c=n-3) ∨ (a=0 ∧ b=1 ∧ c=n-4)
        · clear hL1 hf hs
          rcases hb with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ <;>
            unfold Legitimate leastGap pairMin at hl <;> omega
        · simpa only [maximalRule,ite_eq_right hsmall,ite_eq_right hL1,
            ite_eq_right hf,ite_eq_right hs,ite_eq_right hb,afterLegitimate] using hl

theorem orientedRule_legitimate {n a b c : ℕ} (hn : 10≤n) (ht : a+b+c+3=n)
    (hl : Legitimate a b c) : afterLegitimate a b c (orientedRule n a b c) := by
  by_cases hac : a≤c
  · simp only [orientedRule,ite_eq_left hac]
    exact maximalRule_legitimate hn ht hl
  · simp only [orientedRule,ite_eq_right hac]
    rw [afterLegitimate_reverse]
    exact maximalRule_legitimate hn (by omega) ((legitimate_reverse a b c).mp hl)

theorem legitimate_first_ne_last {n a b c : ℕ} (hn : 10≤n) (ht : a+b+c+3=n)
    (hl : Legitimate a b c) : a≠c := by
  unfold Legitimate leastGap pairMin at hl
  omega

theorem nextGaps_legitimate_iff {n : ℕ} (g : Gaps n) (i : Fin 3) (cmd : RingStep)
    (hf : FreeDirection (rootedGaps g i) cmd) :
    let h := nextGaps g i cmd hf
    Legitimate h.first h.middle h.last ↔ afterLegitimate (rootedGaps g i).first
      (rootedGaps g i).middle (rootedGaps g i).last cmd := by
  fin_cases i
  · cases cmd <;> rfl
  · cases cmd with
    | stay => exact legitimate_rotate g.first g.middle g.last
    | forward => exact legitimate_rotate (g.first+1) (g.middle-1) g.last
    | backward => exact legitimate_rotate (g.first-1) (g.middle+1) g.last
  · cases cmd with
    | stay => exact ((legitimate_rotate g.first g.middle g.last).trans
        (legitimate_rotate g.middle g.last g.first))
    | forward => exact ((legitimate_rotate g.first (g.middle+1) (g.last-1)).trans
        (legitimate_rotate (g.middle+1) (g.last-1) g.first))
    | backward => exact ((legitimate_rotate g.first (g.middle-1) (g.last+1)).trans
        (legitimate_rotate (g.middle-1) (g.last+1) g.first))

theorem updateGaps_legitimate {n : ℕ} (hn : 10≤n) (g : Gaps n) (i : Fin 3)
    (cmd : RingStep) (hc : PhysicalEligible g i cmd)
    (hl : Legitimate g.first g.middle g.last) :
    let h := updateGaps hn g i cmd hc
    Legitimate h.first h.middle h.last := by
  apply (nextGaps_legitimate_iff g i cmd (eligible_free hn g i cmd hc)).mpr
  have hr := (legitimate_rooted g i).mpr hl
  by_cases hs : cmd=.stay
  · simpa only [hs,afterLegitimate] using hr
  · obtain ⟨frame,hframe⟩ := hc hs
    rw [hframe, framedCommand_eq_of_asymmetric g i frame
      (legitimate_first_ne_last hn (rootedGaps g i).total hr),compute_reading]
    exact orientedRule_legitimate hn (rootedGaps g i).total hr

theorem updateGaps_descent {n : ℕ} (hn : 10≤n) (g : Gaps n) (i : Fin 3)
    (cmd : RingStep) (hc : PhysicalEligible g i cmd)
    (hl : ¬Legitimate g.first g.middle g.last) :
    let h := updateGaps hn g i cmd hc
    convergenceRank n h.first h.middle h.last ≤ convergenceRank n g.first g.middle g.last ∧
      (cmd≠.stay → convergenceRank n h.first h.middle h.last <
        convergenceRank n g.first g.middle g.last) := by
  by_cases hs : cmd=.stay
  · subst cmd
    rw [updateGaps_stay]
    exact ⟨le_rfl,fun h => (h rfl).elim⟩
  · obtain ⟨frame,hframe⟩ := hc hs
    subst cmd
    have hd := nextGaps_framed_descent hn g i frame hl hs
    exact ⟨Nat.le_of_lt hd,fun _ => hd⟩

theorem simultaneous_dynamics {n : ℕ} (hn : 10 ≤ n) (g : Gaps n)
    (base : ZMod n) (cmds : Fin 3 → RingStep) (hc : PhysicalBatchEligible g cmds) :
    ∃ (h : Gaps n) (next : ZMod n),
      positions h next = (fun i => RingAsyncBatches.applyCommand
        (positions g base i) true (cmds i)) ∧
      (∀ i ci, PhysicalEligible g i ci → cmds i = .stay → PhysicalEligible h i ci) ∧
      (∀ i, cmds i ≠ .stay → ∀ j,
        RingAsyncBatches.applyCommand (positions g base i) true (cmds i) ≠ positions g base j) ∧
      (Legitimate g.first g.middle g.last → Legitimate h.first h.middle h.last) ∧
      (¬Legitimate h.first h.middle h.last →
        convergenceRank n h.first h.middle h.last ≤ convergenceRank n g.first g.middle g.last ∧
        ((∃ i, cmds i≠.stay) → convergenceRank n h.first h.middle h.last <
          convergenceRank n g.first g.middle g.last)) := by
  let g0 := updateGaps hn g 0 (cmds 0) (hc 0)
  let b0 := nextBase base 0 (cmds 0)
  have h1 : PhysicalEligible g0 1 (cmds 1) :=
    eligible_after_other hn g 1 0 (by decide) (cmds 1) (cmds 0) (hc 1) (hc 0)
  have h2 : PhysicalEligible g0 2 (cmds 2) :=
    eligible_after_other hn g 2 0 (by decide) (cmds 2) (cmds 0) (hc 2) (hc 0)
  let g1 := updateGaps hn g0 1 (cmds 1) h1
  let b1 := nextBase b0 1 (cmds 1)
  have h2' : PhysicalEligible g1 2 (cmds 2) :=
    eligible_after_other hn g0 2 1 (by decide) (cmds 2) (cmds 1) h2 h1
  let g2 := updateGaps hn g1 2 (cmds 2) h2'
  let b2 := nextBase b1 2 (cmds 2)
  have p0 : positions g0 b0 = _ := positions_updateGaps hn g base 0 (cmds 0) (hc 0)
  have p1 : positions g1 b1 = _ := positions_updateGaps hn g0 b0 1 (cmds 1) h1
  have p2 : positions g2 b2 = _ := positions_updateGaps hn g1 b1 2 (cmds 2) h2'
  refine ⟨g2,b2,?_,?_,?_,?_,?_⟩
  · funext i
    fin_cases i <;> simp only [p2,p1,p0] <;> simp
  · intro i ci hi hs
    have hi0 : PhysicalEligible g0 i ci :=
      eligible_after_if_stay hn g cmds i 0 ci hi (hc 0) hs
    have hi1 : PhysicalEligible g1 i ci :=
      eligible_after_if_stay hn g0 cmds i 1 ci hi0 h1 hs
    exact eligible_after_if_stay hn g1 cmds i 2 ci hi1 h2' hs
  · intro i hm
    exact eligible_target_empty hn g base i (cmds i) (hc i) hm
  · intro hl
    exact updateGaps_legitimate hn g1 2 (cmds 2) h2'
      (updateGaps_legitimate hn g0 1 (cmds 1) h1
        (updateGaps_legitimate hn g 0 (cmds 0) (hc 0) hl))
  · intro hfinal
    have hn1 : ¬Legitimate g1.first g1.middle g1.last :=
      fun h => hfinal (updateGaps_legitimate hn g1 2 (cmds 2) h2' h)
    have hn0 : ¬Legitimate g0.first g0.middle g0.last :=
      fun h => hn1 (updateGaps_legitimate hn g0 1 (cmds 1) h1 h)
    have hnold : ¬Legitimate g.first g.middle g.last :=
      fun h => hn0 (updateGaps_legitimate hn g 0 (cmds 0) (hc 0) h)
    obtain ⟨hd0,hs0⟩ := updateGaps_descent hn g 0 (cmds 0) (hc 0) hnold
    obtain ⟨hd1,hs1⟩ := updateGaps_descent hn g0 1 (cmds 1) h1 hn0
    obtain ⟨hd2,hs2⟩ := updateGaps_descent hn g1 2 (cmds 2) h2' hn1
    refine ⟨hd2.trans (hd1.trans hd0), ?_⟩
    rintro ⟨i,hm⟩
    fin_cases i
    · exact lt_of_le_of_lt (hd2.trans hd1) (hs0 hm)
    · exact lt_of_lt_of_le (lt_of_le_of_lt hd2 (hs1 hm)) hd0
    · exact lt_of_lt_of_le (hs2 hm) (hd1.trans hd0)

end MobilityMatters.Variants.ObliviousExploration.CorrectedThree
