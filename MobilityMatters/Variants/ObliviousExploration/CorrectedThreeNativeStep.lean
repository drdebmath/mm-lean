module

public import MobilityMatters.Variants.ObliviousExploration.CorrectedThreeNativeGap

@[expose] public section

/-!
# Actual one-node movement and source gap updates

The source guards themselves imply that a chosen physical direction has an
empty adjacent node. Updating one robot's actual native position therefore
preserves cyclic robot order and changes the gap triple exactly as
`moveTriple` specifies. This is the geometric step of the native/source bridge,
not an assumed transition-simulation or safety certificate.

**Survey linkage (artifact audit, hub task 336, 21 Nov 2026).** Classification (b), supporting lemma file of the corrected three-robot exclusive perpetual exploration chain. The chain ends in `CorrectedThreeSource.correctedThree_sourceTask`, which is used by `Survey.ObliviousExploration.GeneratedRing.correctedThree_solves` and `exclusive_met`. Those prove `Survey.ObliviousExploration.GeneratedRingUpper.berard_generated`, i.e. record `oblivious-exploration/ring-exclusive-perpetual/result/Berard2016Formal` (`Claims.oblivious_exploration.obligation_Berard2016Formal_ring_exclusive_perpetual_1`), and `blin_generated`, i.e. record `.../result/Blin2010Exclusive` (`obligation_Blin2010Exclusive_ring_exclusive_perpetual_0`). It is imported by `CorrectedThreePending`.
-/

namespace MobilityMatters.Variants.ObliviousExploration.CorrectedThree

open Classical MobilityMatters.Common MobilityMatters.Assemble.GraphRobots

/-- The adjacent empty gap required by a physical direction. -/
def FreeDirection {n : ℕ} (g : Gaps n) : RingStep → Prop
  | .stay => True
  | .forward => 0 < g.first
  | .backward => 0 < g.last

theorem maximalRule_forward_free {n a b c : ℕ} (_hn : 10 ≤ n)
    (h : maximalRule n a b c = .forward) : 0 < a := by
  unfold maximalRule at h
  split_ifs at h <;> simp_all <;> omega

theorem maximalRule_backward_free {n a b c : ℕ} (hn : 10 ≤ n)
    (h : maximalRule n a b c = .backward) : 0 < c := by
  unfold maximalRule at h
  split_ifs at h <;> simp_all <;> omega

/-- A maximal-reading source command cannot move onto an occupied neighbour. -/
theorem orientedRule_free {n : ℕ} (hn : 10 ≤ n) (g : Gaps n) :
    FreeDirection g (orientedRule n g.first g.middle g.last) := by
  cases hcmd : orientedRule n g.first g.middle g.last with
  | stay => trivial
  | forward =>
    change 0 < g.first
    unfold orientedRule at hcmd
    split_ifs at hcmd with hac
    · exact maximalRule_forward_free hn hcmd
    · have he : maximalRule n g.last g.middle g.first = .backward := by
        cases hr : maximalRule n g.last g.middle g.first <;> simp_all [flipStep]
      exact maximalRule_backward_free hn he
  | backward =>
    change 0 < g.last
    unfold orientedRule at hcmd
    split_ifs at hcmd with hac
    · exact maximalRule_backward_free hn hcmd
    · have he : maximalRule n g.last g.middle g.first = .forward := by
        cases hr : maximalRule n g.last g.middle g.first <;> simp_all [flipStep]
      exact maximalRule_forward_free hn he

theorem free_reverse_flip {n : ℕ} (g : Gaps n) (cmd : RingStep) :
    FreeDirection g.reverse cmd ↔ FreeDirection g (flipStep cmd) := by
  cases cmd <;> rfl

/-- Both adversarial choices in a symmetric Doubt view have empty targets. -/
theorem framedCommand_free {n : ℕ} (hn : 10 ≤ n) (g : Gaps n)
    (i : Fin 3) (frame : Bool) : FreeDirection (rootedGaps g i) (framedCommand g i frame) := by
  cases frame with
  | false =>
    change FreeDirection (rootedGaps g i)
      (flipStep (compute n (reading (rootedGaps g i).reverse)))
    rw [compute_reading]
    exact (free_reverse_flip _ _).mp (orientedRule_free hn (rootedGaps g i).reverse)
  | true =>
    change FreeDirection (rootedGaps g i) (compute n (reading (rootedGaps g i)))
    rw [compute_reading]
    exact orientedRule_free hn _

/-- Empty-target conditions discharge all natural-subtraction side conditions
of the source gap update. -/
theorem moveTriple_total {n : ℕ} (g : Gaps n) (i : Fin 3) (cmd : RingStep)
    (hf : FreeDirection (rootedGaps g i) cmd) :
    let q := moveTriple g.first g.middle g.last i cmd
    q.1 + q.2.1 + q.2.2 + 3 = n := by
  have ht := g.total
  fin_cases i <;> cases cmd <;>
    simp [moveTriple, FreeDirection, rootedGaps, Gaps.rotate] at hf ⊢ <;> omega

def nextGaps {n : ℕ} (g : Gaps n) (i : Fin 3) (cmd : RingStep)
    (hf : FreeDirection (rootedGaps g i) cmd) : Gaps n :=
  let q := moveTriple g.first g.middle g.last i cmd
  ⟨q.1, q.2.1, q.2.2, moveTriple_total g i cmd hf⟩

/-- Only moving the chosen root robot changes the coordinate base. -/
def nextBase {n : ℕ} (base : ZMod n) (i : Fin 3) (cmd : RingStep) : ZMod n :=
  if i = 0 then
    match cmd with
    | .stay => base
    | .forward => base + 1
    | .backward => base - 1
  else base

private theorem cast_pred {n a : ℕ} (ha : 0 < a) :
    ((a-1 : ℕ) : ZMod n) = (a : ZMod n) - 1 := by
  simpa only [Nat.cast_one] using (Nat.cast_sub (show 1 ≤ a by omega) :
    ((a-1 : ℕ) : ZMod n) = (a : ZMod n) - ((1 : ℕ) : ZMod n))

/-- Exact physical one-robot update, proved for all three roots and both
directions by ring arithmetic. Robot identities are only proof coordinates. -/
theorem positions_nextGaps {n : ℕ} (g : Gaps n) (base : ZMod n)
    (i : Fin 3) (cmd : RingStep) (hf : FreeDirection (rootedGaps g i) cmd) :
    positions (nextGaps g i cmd hf) (nextBase base i cmd) =
      fun j => if j = i then
        (obliviousRingSystem n 3 .strong).move (fun _ => true)
          (fun l => (positions g base l, ())) i cmd
        else positions g base j := by
  fin_cases i
  · cases cmd with
    | stay =>
      funext j
      fin_cases j <;> simp [nextGaps, nextBase, moveTriple, positions, obliviousRingSystem]
    | forward =>
      have hp : 0 < g.first := hf
      have he := cast_pred (n:=n) hp
      funext j
      fin_cases j <;>
        simp [nextGaps, nextBase, moveTriple, positions, obliviousRingSystem, ringSign, he] <;> ring
    | backward =>
      funext j
      fin_cases j <;>
        simp [nextGaps, nextBase, moveTriple, positions, obliviousRingSystem, ringSign] <;> ring
  · cases cmd with
    | stay =>
      funext j
      fin_cases j <;> simp [nextGaps, nextBase, moveTriple, positions, obliviousRingSystem]
    | forward =>
      have hp : 0 < g.middle := hf
      have he := cast_pred (n:=n) hp
      funext j
      fin_cases j <;>
        simp [nextGaps, nextBase, moveTriple, positions, obliviousRingSystem, ringSign, he] <;> ring
    | backward =>
      have hp : 0 < g.first := hf
      have he := cast_pred (n:=n) hp
      funext j
      fin_cases j <;>
        simp [nextGaps, nextBase, moveTriple, positions, obliviousRingSystem, ringSign, he] <;> ring
  · cases cmd with
    | stay =>
      funext j
      fin_cases j <;> simp [nextGaps, nextBase, moveTriple, positions, obliviousRingSystem]
    | forward =>
      funext j
      fin_cases j <;>
        simp [nextGaps, nextBase, moveTriple, positions, obliviousRingSystem, ringSign] <;> ring
    | backward =>
      have hp : 0 < g.middle := hf
      have he := cast_pred (n:=n) hp
      funext j
      fin_cases j <;>
        simp [nextGaps, nextBase, moveTriple, positions, obliviousRingSystem, ringSign, he] <;> ring

/-- A genuine singleton native round of the source program realizes the
proved source gap update in every local frame. -/
theorem native_singleton_positions {n : ℕ} (hn : 10 ≤ n) (d : Multiplicity)
    (g : Gaps n) (base : ZMod n) (adv : Fin 3 → Bool) (i : Fin 3) :
    (fun j => (Common.step (obliviousRingSystem n 3 d) (program.toAlgorithm n d)
      ({i} : Set (Fin 3)) adv (configuration g base) j).1.1) =
      positions (nextGaps g i (framedCommand g i (adv i))
        (framedCommand_free hn g i (adv i))) (nextBase base i (framedCommand g i (adv i))) := by
  unfold program
  have he := positions_nextGaps g base i (framedCommand g i (adv i))
    (framedCommand_free hn g i (adv i))
  funext j
  by_cases hj : j = i
  · subst j
    have hh := (congrFun he i).trans (ite_eq_left (show i = i from rfl))
    rw [hh]
    simp only [Common.step, Set.mem_singleton_iff,
      ObliviousRingProgram.toAlgorithm, configuration]
    change (obliviousRingSystem n 3 d).move adv (fun j => (positions g base j, ())) i
      (compute n ((obliviousRingSystem n 3 d).look adv
        (fun j => (positions g base j, ())) i)) = _
    rw [native_move_framed]
    rfl
  · have hh := (congrFun he j).trans (ite_eq_right hj)
    rw [hh]
    simp [Common.step, Set.mem_singleton_iff, hj, configuration]
    rfl

theorem native_singleton_exclusive {n : ℕ} (hn : 10 ≤ n) (d : Multiplicity)
    (g : Gaps n) (base : ZMod n) (adv : Fin 3 → Bool) (i : Fin 3) :
    Function.Injective (fun j => (Common.step (obliviousRingSystem n 3 d)
      (program.toAlgorithm n d) ({i} : Set (Fin 3)) adv (configuration g base) j).1.1) := by
  rw [native_singleton_positions hn d g base adv i]
  exact positions_injective _ _


theorem leastGap_rotate (a b c : ℕ) : leastGap a b c = leastGap b c a := by
  unfold leastGap
  omega

theorem pairMin_rotate (a b c : ℕ) : pairMin a b c = pairMin b c a := by
  unfold pairMin
  omega

theorem legitimate_rotate (a b c : ℕ) : Legitimate a b c ↔ Legitimate b c a := by
  unfold Legitimate
  rw [leastGap_rotate a b c, pairMin_rotate a b c]

theorem convergenceRank_rotate (n a b c : ℕ) :
    convergenceRank n a b c = convergenceRank n b c a := by
  unfold convergenceRank
  rw [leastGap_rotate a b c, pairMin_rotate a b c]

theorem convergenceRank_rooted {n : ℕ} (g : Gaps n) (i : Fin 3) :
    convergenceRank n (rootedGaps g i).first (rootedGaps g i).middle
      (rootedGaps g i).last = convergenceRank n g.first g.middle g.last := by
  fin_cases i
  · rfl
  · exact (convergenceRank_rotate n g.first g.middle g.last).symm
  · exact ((convergenceRank_rotate n g.first g.middle g.last).trans
      (convergenceRank_rotate n g.middle g.last g.first)).symm

theorem legitimate_rooted {n : ℕ} (g : Gaps n) (i : Fin 3) :
    Legitimate (rootedGaps g i).first (rootedGaps g i).middle
      (rootedGaps g i).last ↔ Legitimate g.first g.middle g.last := by
  fin_cases i
  · rfl
  · exact (legitimate_rotate g.first g.middle g.last).symm
  · exact ((legitimate_rotate g.first g.middle g.last).trans
      (legitimate_rotate g.middle g.last g.first)).symm

theorem nextGaps_rank {n : ℕ} (g : Gaps n) (i : Fin 3) (cmd : RingStep)
    (hf : FreeDirection (rootedGaps g i) cmd) :
    let h := nextGaps g i cmd hf
    convergenceRank n h.first h.middle h.last =
      afterRank n (rootedGaps g i).first (rootedGaps g i).middle
        (rootedGaps g i).last cmd := by
  fin_cases i
  · cases cmd <;> rfl
  · cases cmd with
    | stay => exact convergenceRank_rotate n g.first g.middle g.last
    | forward => exact convergenceRank_rotate n (g.first+1) (g.middle-1) g.last
    | backward => exact convergenceRank_rotate n (g.first-1) (g.middle+1) g.last
  · cases cmd with
    | stay => exact ((convergenceRank_rotate n g.first g.middle g.last).trans
        (convergenceRank_rotate n g.middle g.last g.first))
    | forward => exact ((convergenceRank_rotate n g.first (g.middle+1) (g.last-1)).trans
        (convergenceRank_rotate n (g.middle+1) (g.last-1) g.first))
    | backward => exact ((convergenceRank_rotate n g.first (g.middle-1) (g.last+1)).trans
        (convergenceRank_rotate n (g.middle-1) (g.last+1) g.first))

/-- Even a symmetric source Doubt move selected in the reflected frame
decreases the physical rank. -/
theorem framedCommand_descent {n : ℕ} (hn : 10 ≤ n) (g : Gaps n)
    (i : Fin 3) (frame : Bool) (hl : ¬ Legitimate g.first g.middle g.last)
    (hm : framedCommand g i frame ≠ .stay) :
    afterRank n (rootedGaps g i).first (rootedGaps g i).middle
      (rootedGaps g i).last (framedCommand g i frame) <
      convergenceRank n g.first g.middle g.last := by
  have hroot : ¬ Legitimate (rootedGaps g i).first (rootedGaps g i).middle
      (rootedGaps g i).last := fun h => hl ((legitimate_rooted g i).mp h)
  rw [← convergenceRank_rooted g i]
  cases frame with
  | true =>
    change afterRank n _ _ _ (compute n (reading (rootedGaps g i))) < _
    rw [compute_reading]
    apply orientedRule_descent hn (rootedGaps g i).total hroot
    simpa [framedCommand, physicalCommand, frameGaps, compute_reading] using hm
  | false =>
    change afterRank n _ _ _ (flipStep (compute n (reading (rootedGaps g i).reverse))) < _
    rw [compute_reading, afterRank_reverse]
    rw [convergenceRank_reverse n (rootedGaps g i).first
      (rootedGaps g i).middle (rootedGaps g i).last]
    apply orientedRule_descent hn (rootedGaps g i).reverse.total
    · exact fun h => hroot ((legitimate_reverse _ _ _).mpr h)
    · intro h
      apply hm
      change flipStep (compute n (reading (rootedGaps g i).reverse)) = .stay
      rw [compute_reading, h]
      rfl

theorem nextGaps_framed_descent {n : ℕ} (hn : 10 ≤ n) (g : Gaps n)
    (i : Fin 3) (frame : Bool) (hl : ¬ Legitimate g.first g.middle g.last)
    (hm : framedCommand g i frame ≠ .stay) :
    let h := nextGaps g i (framedCommand g i frame) (framedCommand_free hn g i frame)
    convergenceRank n h.first h.middle h.last <
      convergenceRank n g.first g.middle g.last := by
  dsimp only
  rw [nextGaps_rank]
  exact framedCommand_descent hn g i frame hl hm

/-- An actual fresh nonstay native round, with arbitrary independently chosen
frames, has a genuine next gap representation of strictly smaller rank before
the legitimate cycle. The next representation is constructed from physical
positions rather than supplied as a simulation premise. -/
theorem native_singleton_descent {n : ℕ} (hn : 10 ≤ n) (d : Multiplicity)
    (g : Gaps n) (base : ZMod n) (adv : Fin 3 → Bool) (i : Fin 3)
    (hl : ¬ Legitimate g.first g.middle g.last)
    (hm : framedCommand g i (adv i) ≠ .stay) :
    ∃ (h : Gaps n) (next : ZMod n),
      (fun j => (Common.step (obliviousRingSystem n 3 d) (program.toAlgorithm n d)
        ({i} : Set (Fin 3)) adv (configuration g base) j).1.1) = positions h next ∧
      convergenceRank n h.first h.middle h.last <
        convergenceRank n g.first g.middle g.last := by
  refine ⟨nextGaps g i (framedCommand g i (adv i))
      (framedCommand_free hn g i (adv i)),
    nextBase base i (framedCommand g i (adv i)),
    native_singleton_positions hn d g base adv i, ?_⟩
  exact nextGaps_framed_descent hn g i (adv i) hl hm

end MobilityMatters.Variants.ObliviousExploration.CorrectedThree
