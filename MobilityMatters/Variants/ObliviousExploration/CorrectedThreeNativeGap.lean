module

public import MobilityMatters.Variants.ObliviousExploration.CorrectedThreeCycle

@[expose] public section

/-!
# Arbitrary exclusive three-robot placements and local frames

Every injective native placement has an ordered gap representation up to a
permutation of the engine's hidden robot indices. Reversing a local frame
reverses the rooted gaps. These statements are proved from the actual count
view and move implementation; a view-simulation certificate is not assumed.

Enabled status is independent of the local frame. The physical direction is
frame independent only for asymmetric rooted views. In a symmetric RC2 view
the source's Doubt action may take either direction, as chosen by the adversary.
The bridge deliberately retains that choice rather than silently fixing a
common chirality. Full ASYNC convergence is proved downstream, in
`CorrectedThreeConvergence`.

**Survey linkage (artifact audit, hub task 336, 21 Nov 2026).** Classification (b), supporting lemma file of the corrected three-robot exclusive perpetual exploration chain. The chain ends in `CorrectedThreeSource.correctedThree_sourceTask`, which is used by `Survey.ObliviousExploration.GeneratedRing.correctedThree_solves` and `exclusive_met`. Those prove `Survey.ObliviousExploration.GeneratedRingUpper.berard_generated`, i.e. record `oblivious-exploration/ring-exclusive-perpetual/result/Berard2016Formal` (`Claims.oblivious_exploration.obligation_Berard2016Formal_ring_exclusive_perpetual_1`), and `blin_generated`, i.e. record `.../result/Blin2010Exclusive` (`obligation_Blin2010Exclusive_ring_exclusive_perpetual_0`). It is imported by `CorrectedThreeNativeStep`, `CorrectedThreeTask` and `CorrectedThreeViewOrder`.
-/

namespace MobilityMatters.Variants.ObliviousExploration.CorrectedThree

open Classical MobilityMatters.Common MobilityMatters.Assemble.GraphRobots

/-- Three distinct natural values can be listed in increasing order by a
permutation. The six cases are the elementary ordering argument, not a search
over robots' protocols or ring executions. -/
theorem exists_increasing_perm (f : Fin 3 → ℕ) (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin 3), f (σ 0) < f (σ 1) ∧ f (σ 1) < f (σ 2) := by
  have h01 : f 0 ≠ f 1 := fun he => (by decide : (0 : Fin 3) ≠ 1) (hf he)
  have h02 : f 0 ≠ f 2 := fun he => (by decide : (0 : Fin 3) ≠ 2) (hf he)
  have h12 : f 1 ≠ f 2 := fun he => (by decide : (1 : Fin 3) ≠ 2) (hf he)
  by_cases hab : f 0 < f 1
  · by_cases hbc : f 1 < f 2
    · exact ⟨Equiv.refl _, hab, hbc⟩
    · have hcb : f 2 < f 1 := by omega
      by_cases hac : f 0 < f 2
      · refine ⟨Equiv.swap 1 2, ?_⟩
        simpa [Equiv.swap_apply_def] using And.intro hac hcb
      · have hca : f 2 < f 0 := by omega
        refine ⟨rotateIndex.symm, ?_⟩
        simpa [rotateIndex] using And.intro hca hab
  · have hba : f 1 < f 0 := by omega
    by_cases hac : f 0 < f 2
    · refine ⟨Equiv.swap 0 1, ?_⟩
      simpa [Equiv.swap_apply_def] using And.intro hba hac
    · have hca : f 2 < f 0 := by omega
      by_cases hbc : f 1 < f 2
      · refine ⟨rotateIndex, ?_⟩
        simpa [rotateIndex] using And.intro hbc hca
      · have hcb : f 2 < f 1 := by omega
        refine ⟨Equiv.swap 0 2, ?_⟩
        simpa [Equiv.swap_apply_def] using And.intro hcb hba

/-- Gaps obtained from three increasing representatives in `[0,n)`. -/
def gapsOfOrdered (n a b c : ℕ) (hab : a < b) (hbc : b < c) (hcn : c < n) : Gaps n :=
  ⟨b-a-1, c-b-1, n-c+a-1, by omega⟩

theorem positions_gapsOfOrdered (n a b c : ℕ) (hab : a < b) (hbc : b < c)
    (hcn : c < n) :
    positions (gapsOfOrdered n a b c hab hbc hcn) (a : ZMod n) =
      ![(a : ZMod n), (b : ZMod n), (c : ZMod n)] := by
  have hfirst : a + (b-a-1+1) = b := by omega
  have hsecond : a + ((b-a-1)+(c-b-1)+2) = c := by omega
  funext i
  fin_cases i
  · rfl
  · change (a : ZMod n) + ((b-a-1+1 : ℕ) : ZMod n) = (b : ZMod n)
    simpa only [Nat.cast_add] using congrArg (fun z : ℕ => (z : ZMod n)) hfirst
  · change (a : ZMod n) + (((b-a-1)+(c-b-1)+2 : ℕ) : ZMod n) = (c : ZMod n)
    simpa only [Nat.cast_add] using congrArg (fun z : ℕ => (z : ZMod n)) hsecond

/-- Every tower-free placement has genuine nonnegative empty gaps whose sum
is `n-3`; the permutation is a proof coordinate and is not observed by robots. -/
theorem exists_gap_representation {n : ℕ} (hn : 3 ≤ n)
    (pos : Fin 3 → ZMod n) (hinj : Function.Injective pos) :
    ∃ (g : Gaps n) (base : ZMod n) (σ : Equiv.Perm (Fin 3)),
      positions g base = fun i => pos (σ i) := by
  let : NeZero n := ⟨by omega⟩
  have hv : Function.Injective (fun i => (pos i).val) := by
    intro i j hij
    exact hinj (ZMod.val_injective n hij)
  obtain ⟨σ, hab, hbc⟩ := exists_increasing_perm (fun i => (pos i).val) hv
  let a := (pos (σ 0)).val
  let b := (pos (σ 1)).val
  let c := (pos (σ 2)).val
  have hcn : c < n := ZMod.val_lt _
  refine ⟨gapsOfOrdered n a b c hab hbc hcn, pos (σ 0), σ, ?_⟩
  have he := positions_gapsOfOrdered n a b c hab hbc hcn
  have hcast : (a : ZMod n) = pos (σ 0) := ZMod.natCast_zmod_val _
  rw [← hcast, he]
  funext i
  fin_cases i <;> simp [a, b, c]

/-- Reversing the rooted native reading reverses the gap triple. -/
theorem reading_reverse {n : ℕ} (g : Gaps n) (x : ZMod n) :
    reading g.reverse x = reading g (-x) := by
  have hsum : ((g.first+g.middle+g.last+3 : ℕ) : ZMod n) = 0 := by
    rw [g.total]
    simp
  push_cast at hsum
  have hfirst : -((g.first+1 : ℕ) : ZMod n) = ((g.last+g.middle+2 : ℕ) : ZMod n) := by
    push_cast
    linear_combination -hsum
  have hsecond : -((g.first+g.middle+2 : ℕ) : ZMod n) = ((g.last+1 : ℕ) : ZMod n) := by
    push_cast
    linear_combination -hsum
  have he :
      (x = 0 ∨ x = ((g.last+1 : ℕ) : ZMod n) ∨
        x = ((g.last+g.middle+2 : ℕ) : ZMod n)) ↔
      (-x = 0 ∨ -x = ((g.first+1 : ℕ) : ZMod n) ∨
        -x = ((g.first+g.middle+2 : ℕ) : ZMod n)) := by
    rw [neg_eq_zero]
    rw [neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, hfirst, hsecond]
    tauto
  simp only [reading, Gaps.reverse, he]

def frameGaps {n : ℕ} (g : Gaps n) (i : Fin 3) : Bool → Gaps n
  | true => rootedGaps g i
  | false => (rootedGaps g i).reverse

theorem multiplicityReading_reading (d : Multiplicity) {n : ℕ} (g : Gaps n)
    (x : ZMod n) : multiplicityReading d (reading g x) = reading g x := by
  cases d <;> unfold reading multiplicityReading <;> split_ifs <;> simp

/-- Actual views in every independently chosen local frame, including the
source's weak multiplicity mode. No common frame/chirality is supplied. -/
theorem nativeLook_framed {n : ℕ} (d : Multiplicity) (g : Gaps n) (base : ZMod n)
    (adv : Fin 3 → Bool) (i : Fin 3) :
    (obliviousRingSystem n 3 d).look adv (fun j => (positions g base j, ())) i =
      reading (frameGaps g i (adv i)) := by
  funext x
  change multiplicityReading d
    (ringCount (positions g base) (positions g base i + ringSign n (adv i) * x)) = _
  cases hb : adv i with
  | false =>
    simp only [frameGaps, ringSign, neg_one_mul]
    rw [ringCount_rooted, multiplicityReading_reading, ← reading_reverse]
  | true =>
    simp only [frameGaps, ringSign, one_mul]
    rw [ringCount_rooted, multiplicityReading_reading]

/-- The arbitrary-placement view is obtained by the proved geometric
representation and actual count reindexing, not by assuming view equivalence. -/
theorem nativeLook_of_representation {n : ℕ} (d : Multiplicity)
    (pos : Fin 3 → ZMod n) (g : Gaps n) (base : ZMod n)
    (σ : Equiv.Perm (Fin 3)) (hpos : positions g base = fun j => pos (σ j))
    (adv : Fin 3 → Bool) (i : Fin 3) :
    (obliviousRingSystem n 3 d).look adv (fun j => (pos j, ())) (σ i) =
      reading (frameGaps g i (adv (σ i))) := by
  have hp : pos (σ i) = positions g base i := (congrFun hpos i).symm
  funext x
  change multiplicityReading d
    (ringCount pos (pos (σ i) + ringSign n (adv (σ i)) * x)) = _
  rw [hp, ← ringCount_permute pos σ, ← hpos]
  have hv := congrFun (nativeLook_framed d g base (fun j => adv (σ j)) i) x
  exact hv

/-- Translate a local direction into the fixed proof orientation. This is
engine bookkeeping, not orientation information given to the program. -/
def physicalCommand (frame : Bool) (cmd : RingStep) : RingStep :=
  if frame then cmd else flipStep cmd

theorem native_move_physicalCommand {n : ℕ} (d : Multiplicity)
    (adv : Fin 3 → Bool) (cfg : Fin 3 → ZMod n × Unit) (i : Fin 3) (cmd : RingStep) :
    (obliviousRingSystem n 3 d).move adv cfg i cmd =
      (obliviousRingSystem n 3 d).move (fun _ => true) cfg i
        (physicalCommand (adv i) cmd) := by
  cases hb : adv i <;> cases cmd <;>
    simp [obliviousRingSystem, physicalCommand, flipStep, ringSign, hb, sub_eq_add_neg]

noncomputable def framedCommand {n : ℕ} (g : Gaps n) (i : Fin 3) (frame : Bool) : RingStep :=
  physicalCommand frame (compute n (reading (frameGaps g i frame)))

theorem physicalCommand_eq_stay_iff (frame : Bool) (cmd : RingStep) :
    physicalCommand frame cmd = .stay ↔ cmd = .stay := by
  cases frame <;> cases cmd <;> simp [physicalCommand, flipStep]

/-- The source maximal-view rule is reflection-equivariant at asymmetric
roots. The excluded symmetric case is exactly where Doubt may choose either way. -/
theorem orientedRule_reverse_asymmetric (n a b c : ℕ) (hne : a ≠ c) :
    orientedRule n c b a = flipStep (orientedRule n a b c) := by
  by_cases hac : a ≤ c
  · have hca : ¬ c ≤ a := by omega
    simp [orientedRule, hac, hca]
  · have hca : c ≤ a := by omega
    simp [orientedRule, hac, hca]

theorem framedCommand_eq_of_asymmetric {n : ℕ} (g : Gaps n) (i : Fin 3)
    (frame : Bool) (hne : (rootedGaps g i).first ≠ (rootedGaps g i).last) :
    framedCommand g i frame = compute n (reading (rootedGaps g i)) := by
  cases frame with
  | false =>
    change flipStep (compute n (reading (rootedGaps g i).reverse)) = _
    simp only [compute_reading, Gaps.reverse]
    rw [orientedRule_reverse_asymmetric _ _ _ _ hne, flipStep_flipStep]
  | true => rfl

/-- Local reflection never changes whether a robot is enabled. -/
theorem framedCommand_eq_stay_iff {n : ℕ} (g : Gaps n) (i : Fin 3) (frame : Bool) :
    framedCommand g i frame = .stay ↔ compute n (reading (rootedGaps g i)) = .stay := by
  by_cases he : (rootedGaps g i).first = (rootedGaps g i).last
  · have hrev : (rootedGaps g i).reverse = rootedGaps g i :=
      Gaps.ext he.symm rfl he
    cases frame with
    | false =>
      change physicalCommand false (compute n (reading (rootedGaps g i).reverse)) = .stay ↔ _
      rw [hrev, physicalCommand_eq_stay_iff]
    | true => rfl
  · rw [framedCommand_eq_of_asymmetric g i frame he]

/-- Physical movement of the actual program is the explicit framed source
command. This retains adversarial Doubt directions at symmetric views. -/
theorem native_move_framed {n : ℕ} (d : Multiplicity) (g : Gaps n) (base : ZMod n)
    (adv : Fin 3 → Bool) (i : Fin 3) :
    (obliviousRingSystem n 3 d).move adv (fun j => (positions g base j, ())) i
      (compute n ((obliviousRingSystem n 3 d).look adv
        (fun j => (positions g base j, ())) i)) =
      (obliviousRingSystem n 3 d).move (fun _ => true)
        (fun j => (positions g base j, ())) i (framedCommand g i (adv i)) := by
  rw [nativeLook_framed]
  exact native_move_physicalCommand d adv _ i _

end MobilityMatters.Variants.ObliviousExploration.CorrectedThree
