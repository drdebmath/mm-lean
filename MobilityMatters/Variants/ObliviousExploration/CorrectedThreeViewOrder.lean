module

public import MobilityMatters.Variants.ObliviousExploration.CorrectedThreeNativeGap

@[expose] public section

/-!
# Lexicographic rooted readings and local orientation (corrected program)

The source compares rooted multiplicity readings lexicographically, taking
1 to be greater than 0. This file proves the local orientation prerequisite
only; it does not establish global correctness or ASYNC safety.

**Survey linkage (artifact audit, hub task 336, 21 Nov 2026).** Classification (d), dead: no module imports this file, and it is
allowlisted as unreachable in `scripts/unreachable_allowlist.txt` ("variant development not
wired to a generated model"). It bears on record
`oblivious-exploration/ring-exclusive-perpetual/result/Berard2016Formal`
(`Claims.oblivious_exploration.obligation_Berard2016Formal_ring_exclusive_perpetual_1`), but that
row's proof, `CorrectedThreeSource.correctedThree_sourceTask` via
`Survey.ObliviousExploration.GeneratedRingUpper.berard_generated`, does not use it: the frame
facts the chain needs come from `CorrectedThreeNativeGap` and `CorrectedThreeEnabled`.
-/

namespace MobilityMatters.Variants.ObliviousExploration.CorrectedThree

/-- Strict lexicographic order on the native readings at offsets `0, ..., n-1`. -/
def ReadingGreater {n : ℕ} (v w : MobilityMatters.Assemble.GraphRobots.RingView n) : Prop :=
  ∃ k : ℕ, k < n ∧ (∀ j : ℕ, j < k → v (j : ZMod n) = w (j : ZMod n)) ∧
    w (k : ZMod n) < v (k : ZMod n)

private theorem cast_eq_below {n a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  have hm := (ZMod.natCast_eq_natCast_iff' a b n).mp h
  simpa only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hm

/-- Up to the first occupied node, the reading is exactly the root bit. -/
theorem reading_before_first {n : ℕ} (g : Gaps n) (j : ℕ)
    (hj : j < g.first + 1) :
    reading g (j : ZMod n) = if j = 0 then 1 else 0 := by
  have ht := g.total
  have hjn : j < n := by omega
  have hf : g.first + 1 < n := by omega
  have hs : g.first + g.middle + 2 < n := by omega
  have h0 : ((j : ℕ) : ZMod n) = 0 ↔ j = 0 := by
    constructor
    · intro h
      apply cast_eq_below hjn (by omega : 0 < n)
      simpa using h
    · intro h; subst j; simp
  have h1 : (j : ZMod n) ≠ ((g.first + 1 : ℕ) : ZMod n) := by
    intro h
    have := cast_eq_below hjn hf h
    omega
  have h2 : (j : ZMod n) ≠ ((g.first + g.middle + 2 : ℕ) : ZMod n) := by
    intro h
    have := cast_eq_below hjn hs h
    omega
  simp only [reading, h0, h1, h2, or_false]

/-- The first non-root robot contributes a 1 at its natural offset. -/
theorem reading_at_first {n : ℕ} (g : Gaps n) :
    reading g ((g.first + 1 : ℕ) : ZMod n) = 1 := by
  simp [reading]

/-- The first differing offset and its two bits, in the source's maximal convention. -/
theorem first_lt_last_witness {n : ℕ} (g : Gaps n) (h : g.first < g.last) :
    g.first + 1 < n ∧
    (∀ j : ℕ, j < g.first + 1 →
      reading g (j : ZMod n) = reading g.reverse (j : ZMod n)) ∧
    reading g ((g.first + 1 : ℕ) : ZMod n) = 1 ∧
    reading g.reverse ((g.first + 1 : ℕ) : ZMod n) = 0 := by
  have ht := g.total
  refine ⟨by omega, ?_, reading_at_first g, ?_⟩
  · intro j hj
    rw [reading_before_first g j hj, reading_before_first g.reverse j (by simp [Gaps.reverse]; omega)]
  · rw [reading_before_first g.reverse (g.first + 1) (by simp [Gaps.reverse]; omega)]
    simp

/-- A smaller first gap produces the lexicographically maximal reading. -/
theorem reading_greater_reverse {n : ℕ} (g : Gaps n) (h : g.first < g.last) :
    ReadingGreater (reading g) (reading g.reverse) := by
  obtain ⟨hb, hp, h1, h0⟩ := first_lt_last_witness g h
  exact ⟨g.first + 1, hb, hp, by rw [h0, h1]; decide⟩

@[simp] theorem reverse_reverse {n : ℕ} (g : Gaps n) : g.reverse.reverse = g := by
  apply Gaps.ext <;> rfl

/-- If the last gap is smaller, the reversed reading is maximal instead. -/
theorem reverse_reading_greater {n : ℕ} (g : Gaps n) (h : g.last < g.first) :
    ReadingGreater (reading g.reverse) (reading g) := by
  simpa using reading_greater_reverse g.reverse (by simpa [Gaps.reverse] using h)

/-- Equal end gaps give identical readings, not a strict orientation choice. -/
theorem reading_eq_reverse {n : ℕ} (g : Gaps n) (h : g.first = g.last) :
    reading g = reading g.reverse := by
  have hg : g = g.reverse := by
    apply Gaps.ext <;> simp [Gaps.reverse, h]
  exact congrArg reading hg

/-- The two valid readings tie exactly for equal end gaps. -/
theorem reading_eq_reverse_iff {n : ℕ} (g : Gaps n) :
    reading g = reading g.reverse ↔ g.first = g.last := by
  constructor
  · intro h
    have hg := reading_injective h
    simpa [Gaps.reverse] using congrArg Gaps.first hg
  · exact reading_eq_reverse g

/-- If one native look is a valid reading, the opposite orientation sees its reversal. -/
theorem look_flip_of_reading {n k : ℕ}
    (d : MobilityMatters.Common.Multiplicity)
    (adv : Fin k → Bool) (c : Fin k → ZMod n × Unit) (i : Fin k)
    (g : Gaps n)
    (h : (MobilityMatters.Assemble.GraphRobots.obliviousRingSystem n k d).look adv c i = reading g) :
    (MobilityMatters.Assemble.GraphRobots.obliviousRingSystem n k d).look
      (Function.update adv i (!adv i)) c i = reading g.reverse := by
  funext x
  rw [MobilityMatters.Assemble.GraphRobots.obliviousRingSystem_look_flip, h, reading_reverse]

/-- Every actual tower-free placement supplies a reading in the observer's
chosen frame, and the opposite frame supplies its reversal. -/
theorem native_exists_reading {n : ℕ} (hn : 3 ≤ n)
    (d : MobilityMatters.Common.Multiplicity) (pos : Fin 3 → ZMod n)
    (hinj : Function.Injective pos) (adv : Fin 3 → Bool) (i : Fin 3) :
    ∃ g : Gaps n,
      (MobilityMatters.Assemble.GraphRobots.obliviousRingSystem n 3 d).look adv
        (fun j => (pos j, ())) i = reading g ∧
      (MobilityMatters.Assemble.GraphRobots.obliviousRingSystem n 3 d).look
        (Function.update adv i (!adv i)) (fun j => (pos j, ())) i = reading g.reverse := by
  obtain ⟨g, base, σ, hp⟩ := exists_gap_representation hn pos hinj
  let j := σ.symm i
  have hi : σ j = i := σ.apply_symm_apply i
  have h := nativeLook_of_representation d pos g base σ hp adv j
  rw [hi] at h
  exact ⟨frameGaps g j (adv i), h, look_flip_of_reading d adv _ i _ h⟩

/-- Strict lexicographic comparison cannot hold in both directions. -/
theorem readingGreater_asymm {n : ℕ} {v w : MobilityMatters.Assemble.GraphRobots.RingView n}
    (h : ReadingGreater v w) : ¬ ReadingGreater w v := by
  rintro ⟨l, _, hl, hlt⟩
  obtain ⟨k, _, hk, hgt⟩ := h
  rcases lt_trichotomy k l with hkl | hkl | hkl
  · have he := hl k hkl
    omega
  · subst l
    omega
  · have he := hk l hkl
    omega

/-- Exact local maximal-reading trichotomy for an actual native placement.
The gap witness and both view equalities are consequences of the placement,
not hypotheses. -/
theorem native_maximal_reading_trichotomy {n : ℕ} (hn : 3 ≤ n)
    (d : MobilityMatters.Common.Multiplicity) (pos : Fin 3 → ZMod n)
    (hinj : Function.Injective pos) (adv : Fin 3 → Bool) (i : Fin 3) :
    ∃ g : Gaps n,
      let v := (MobilityMatters.Assemble.GraphRobots.obliviousRingSystem n 3 d).look adv
        (fun j => (pos j, ())) i
      let w := (MobilityMatters.Assemble.GraphRobots.obliviousRingSystem n 3 d).look
        (Function.update adv i (!adv i)) (fun j => (pos j, ())) i
      v = reading g ∧ w = reading g.reverse ∧
      (ReadingGreater v w ↔ g.first < g.last) ∧
      (ReadingGreater w v ↔ g.last < g.first) ∧
      (v = w ↔ g.first = g.last) := by
  obtain ⟨g, hv, hw⟩ := native_exists_reading hn d pos hinj adv i
  refine ⟨g, hv, hw, ?_, ?_, ?_⟩
  · rw [hv, hw]
    constructor
    · intro h
      by_contra hnlt
      have hle : g.last ≤ g.first := by omega
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact readingGreater_asymm h (reverse_reading_greater g hlt)
      · have he := reading_eq_reverse g heq.symm
        rw [he] at h
        exact readingGreater_asymm h h
    · exact reading_greater_reverse g
  · rw [hv, hw]
    constructor
    · intro h
      by_contra hnlt
      have hle : g.first ≤ g.last := by omega
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact readingGreater_asymm h (reading_greater_reverse g hlt)
      · have he := reading_eq_reverse g heq
        rw [he] at h
        exact readingGreater_asymm h h
    · exact reverse_reading_greater g
  · rw [hv, hw]
    exact reading_eq_reverse_iff g

/-- The first branch of the existing rule is selected for a maximal original reading. -/
theorem orientedRule_first_of_first_lt_last {n : ℕ} (g : Gaps n)
    (h : g.first < g.last) :
    orientedRule n g.first g.middle g.last = maximalRule n g.first g.middle g.last := by
  simp [orientedRule, Nat.le_of_lt h]

/-- The other branch uses the maximal reversed reading and flips its direction. -/
theorem orientedRule_reverse_of_last_lt_first {n : ℕ} (g : Gaps n)
    (h : g.last < g.first) :
    orientedRule n g.first g.middle g.last =
      flipStep (maximalRule n g.last g.middle g.first) := by
  simp [orientedRule, Nat.not_le_of_gt h]

/-- Table 7's RC2 guard is reached: neither the size guard nor any of the
preceding RL1, RL2, RL3, RC1 or RC3 guards can preempt it. The source permits
`middle = 0`; equal gaps throughout are excluded by `hne`. -/
theorem rc2_guard_precedence {n : ℕ} (g : Gaps n) (hn : 10 ≤ n)
    (hpos : 0 < g.first) (heq : g.first = g.last)
    (hne : g.first ≠ g.middle) :
    maximalRule n g.first g.middle g.last = .forward := by
  have hsize : ¬ n < 10 := by omega
  have hrl1 : ¬ (g.first = 0 ∧ g.middle = 2 ∧ g.last = n - 5) := by omega
  have hrl2 : ¬ (g.first = 1 ∧ g.middle = n - 6 ∧ g.last = 2) := by omega
  have hrl3 : ¬ (g.first = 3 ∧ g.middle = 0 ∧ g.last = n - 6) := by
    have ht := g.total
    omega
  have hrc1 : ¬ (4 ≤ g.first ∧ g.middle = 0 ∧ g.first < g.last) := by omega
  have hrc3 : ¬ (0 < g.first ∧ g.first < g.last ∧ g.last < g.middle ∧
      ¬ (g.first = 1 ∧ g.last = 2)) := by omega
  have hprev : ¬ ((g.first = 1 ∧ g.middle = n - 6 ∧ g.last = 2) ∨
      (g.first = 3 ∧ g.middle = 0 ∧ g.last = n - 6) ∨
      (4 ≤ g.first ∧ g.middle = 0 ∧ g.first < g.last) ∨
      (0 < g.first ∧ g.first < g.last ∧ g.last < g.middle ∧
        ¬ (g.first = 1 ∧ g.last = 2))) := by
    tauto
  simp only [maximalRule, if_neg hsize, if_neg hrl1, if_neg hprev,
    if_pos (And.intro hpos (And.intro heq hne))]

/-- Table 7 RC1: the source guard reaches the forward branch. -/
theorem rc1_source_guard_action {n : ℕ} (g : Gaps n) (hn : 10 ≤ n)
    (ha : 4 ≤ g.first) (hb : g.middle = 0) (hc : g.first < g.last) :
    maximalRule n g.first g.middle g.last = .forward := by
  have hs : ¬ n < 10 := by omega
  have hl : ¬ (g.first = 0 ∧ g.middle = 2 ∧ g.last = n - 5) := by omega
  have hp : (g.first = 1 ∧ g.middle = n - 6 ∧ g.last = 2) ∨
      (g.first = 3 ∧ g.middle = 0 ∧ g.last = n - 6) ∨
      (4 ≤ g.first ∧ g.middle = 0 ∧ g.first < g.last) ∨
      (0 < g.first ∧ g.first < g.last ∧ g.last < g.middle ∧
        ¬ (g.first = 1 ∧ g.last = 2)) := Or.inr (Or.inr (Or.inl ⟨ha, hb, hc⟩))
  simp only [maximalRule, if_neg hs, if_neg hl, if_pos hp]

/-- Table 7 RC3: the excluded RL2 shape is part of the source guard. -/
theorem rc3_source_guard_action {n : ℕ} (g : Gaps n) (hn : 10 ≤ n)
    (ha : 0 < g.first) (hac : g.first < g.last) (hcb : g.last < g.middle)
    (hex : ¬ (g.first = 1 ∧ g.last = 2)) :
    maximalRule n g.first g.middle g.last = .forward := by
  have hs : ¬ n < 10 := by omega
  have hl : ¬ (g.first = 0 ∧ g.middle = 2 ∧ g.last = n - 5) := by omega
  have hp : (g.first = 1 ∧ g.middle = n - 6 ∧ g.last = 2) ∨
      (g.first = 3 ∧ g.middle = 0 ∧ g.last = n - 6) ∨
      (4 ≤ g.first ∧ g.middle = 0 ∧ g.first < g.last) ∨
      (0 < g.first ∧ g.first < g.last ∧ g.last < g.middle ∧
        ¬ (g.first = 1 ∧ g.last = 2)) := Or.inr (Or.inr (Or.inr ⟨ha, hac, hcb, hex⟩))
  simp only [maximalRule, if_neg hs, if_neg hl, if_pos hp]

/-- Table 7 RC4, including the precedence of the earlier branches. -/
theorem rc4_source_guard_action {n : ℕ} (g : Gaps n) (hn : 10 ≤ n)
    (ha : g.first = 0) (hb : g.middle = 0) (hc : g.last = n - 3) :
    maximalRule n g.first g.middle g.last = .backward := by
  simp [maximalRule, show ¬ n < 10 by omega, ha, hb, hc]

/-- Section 7.3 corrected RC5, including the precedence of earlier branches. -/
theorem rc5_corrected_source_guard_action {n : ℕ} (g : Gaps n) (hn : 10 ≤ n)
    (ha : g.first = 0) (hb : g.middle = 1) (hc : g.last = n - 4) :
    maximalRule n g.first g.middle g.last = .backward := by
  simp [maximalRule, show ¬ n < 10 by omega, ha, hb, hc]

/-- RC2 chooses forward in the local observed frame. -/
theorem rc2_compute_observed {n : ℕ} (g : Gaps n) (hn : 10 ≤ n)
    (hpos : 0 < g.first) (heq : g.first = g.last)
    (hne : g.first ≠ g.middle) : compute n (reading g) = .forward := by
  rw [compute_reading]
  simp only [orientedRule, if_pos (Nat.le_of_eq heq)]
  exact rc2_guard_precedence g hn hpos heq hne

/-- Both independently legal local frames see the same symmetric reading and
choose forward, but their physical commands are opposite. No shared chirality
is supplied to the program. -/
theorem rc2_framed_doubt {n : ℕ} (g : Gaps n) (i : Fin 3) (hn : 10 ≤ n)
    (hpos : 0 < (rootedGaps g i).first)
    (heq : (rootedGaps g i).first = (rootedGaps g i).last)
    (hne : (rootedGaps g i).first ≠ (rootedGaps g i).middle) :
    reading (frameGaps g i true) = reading (frameGaps g i false) ∧
    compute n (reading (frameGaps g i true)) = .forward ∧
    compute n (reading (frameGaps g i false)) = .forward ∧
    framedCommand g i true = .forward ∧ framedCommand g i false = .backward := by
  have hv := reading_eq_reverse (rootedGaps g i) heq
  have hc := rc2_compute_observed (rootedGaps g i) hn hpos heq hne
  have hc' : compute n (reading (rootedGaps g i).reverse) = .forward := by
    rw [← hv]
    exact hc
  simp [frameGaps, framedCommand, physicalCommand, flipStep, hv, hc, hc']

open MobilityMatters.Assemble.GraphRobots

/-- A witness must be a reading of the actual placement, not merely an
abstract RC2 triple. The two Moves below are separate possible activations
from the same configuration, not claims about pending ASYNC actions. -/
theorem native_rc2_doubt {n : ℕ} (hn : 10 ≤ n)
    (d : MobilityMatters.Common.Multiplicity) (pos : Fin 3 → ZMod n)
    (hinj : Function.Injective pos) (adv : Fin 3 → Bool) (i : Fin 3)
    (g : Gaps n)
    (hview : (obliviousRingSystem n 3 d).look adv (fun j => (pos j, ())) i = reading g)
    (hpos : 0 < g.first) (heq : g.first = g.last) (hne : g.first ≠ g.middle) :
    let other := Function.update adv i (!adv i)
    (∀ j, j ≠ i → other j = adv j) ∧ other i ≠ adv i ∧
    (obliviousRingSystem n 3 d).look adv (fun j => (pos j, ())) i =
      (obliviousRingSystem n 3 d).look other (fun j => (pos j, ())) i ∧
    (obliviousRingSystem n 3 d).move adv (fun j => (pos j, ())) i
      (program.compute n ((obliviousRingSystem n 3 d).look adv (fun j => (pos j, ())) i)) =
      pos i + ringSign n (adv i) ∧
    (obliviousRingSystem n 3 d).move other (fun j => (pos j, ())) i
      (program.compute n ((obliviousRingSystem n 3 d).look other (fun j => (pos j, ())) i)) =
      pos i - ringSign n (adv i) := by
  obtain ⟨g', hv, hw, _, _, htie⟩ :=
    native_maximal_reading_trichotomy (by omega) d pos hinj adv i
  have hgg : g' = g := reading_injective (hv.symm.trans hview)
  subst g'
  have hlooks := htie.mpr heq
  have hc : compute n ((obliviousRingSystem n 3 d).look adv (fun j => (pos j, ())) i) = .forward := by
    rw [hview]
    exact rc2_compute_observed g hn hpos heq hne
  have hc' : compute n ((obliviousRingSystem n 3 d).look
      (Function.update adv i (!adv i)) (fun j => (pos j, ())) i) = .forward := by
    rw [← hlooks]
    exact hc
  refine ⟨?_, ?_, hlooks, ?_, ?_⟩
  · intro j hj
    simp [Function.update, hj]
  · simp
  · change (obliviousRingSystem n 3 d).move adv (fun j => (pos j, ())) i
      (compute n ((obliviousRingSystem n 3 d).look adv (fun j => (pos j, ())) i)) = _
    rw [hc]
    trans (obliviousRingSystem n 3 d).move (fun _ => true) (fun j => (pos j, ())) i
      (physicalCommand (adv i) .forward)
    · exact native_move_physicalCommand d adv (fun j => (pos j, ())) i .forward
    · cases hb : adv i <;>
        simp [obliviousRingSystem, physicalCommand, flipStep, ringSign, hb, sub_eq_add_neg]
  · change (obliviousRingSystem n 3 d).move (Function.update adv i (!adv i))
      (fun j => (pos j, ())) i (compute n ((obliviousRingSystem n 3 d).look
        (Function.update adv i (!adv i)) (fun j => (pos j, ())) i)) = _
    rw [hc']
    trans (obliviousRingSystem n 3 d).move (fun _ => true) (fun j => (pos j, ())) i
      (physicalCommand ((Function.update adv i (!adv i)) i) .forward)
    · exact native_move_physicalCommand d (Function.update adv i (!adv i))
        (fun j => (pos j, ())) i .forward
    · cases hb : adv i <;>
        simp [obliviousRingSystem, physicalCommand, flipStep, ringSign, hb, sub_eq_add_neg]

/-- Opposite unit moves have distinct destinations on a ring of this size. -/
theorem opposite_destinations_ne {n : ℕ} (hn : 10 ≤ n)
    (pos : Fin 3 → ZMod n) (adv : Fin 3 → Bool) (i : Fin 3) :
    pos i + ringSign n (adv i) ≠ pos i - ringSign n (adv i) := by
  have hunit : (1 : ZMod n) ≠ -1 := by
    intro h
    have htwo : (2 : ZMod n) = 0 := by linear_combination h
    have hnat := cast_eq_below (by omega : 2 < n) (by omega : 0 < n)
      (show ((2 : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) by simpa using htwo)
    omega
  intro h
  have hs : ringSign n (adv i) = -ringSign n (adv i) := by
    apply add_left_cancel (a := pos i)
    simpa [sub_eq_add_neg] using h
  cases hb : adv i <;> simp [ringSign, hb] at hs
  · exact hunit hs.symm
  · exact hunit hs

/-- The same RC2 view permits two alternative activations with distinct
physical destinations. These are not simultaneous moves or pending ASYNC
operations; the RC2 gap and actual-view hypotheses remain conditional. -/
theorem native_rc2_distinct_destinations {n : ℕ} (hn : 10 ≤ n)
    (d : MobilityMatters.Common.Multiplicity) (pos : Fin 3 → ZMod n)
    (hinj : Function.Injective pos) (adv : Fin 3 → Bool) (i : Fin 3)
    (g : Gaps n)
    (hview : (obliviousRingSystem n 3 d).look adv (fun j => (pos j, ())) i = reading g)
    (hpos : 0 < g.first) (heq : g.first = g.last) (hne : g.first ≠ g.middle) :
    let other := Function.update adv i (!adv i)
    (obliviousRingSystem n 3 d).look adv (fun j => (pos j, ())) i =
      (obliviousRingSystem n 3 d).look other (fun j => (pos j, ())) i ∧
    (obliviousRingSystem n 3 d).move adv (fun j => (pos j, ())) i
      (program.compute n ((obliviousRingSystem n 3 d).look adv (fun j => (pos j, ())) i)) =
      pos i + ringSign n (adv i) ∧
    (obliviousRingSystem n 3 d).move other (fun j => (pos j, ())) i
      (program.compute n ((obliviousRingSystem n 3 d).look other (fun j => (pos j, ())) i)) =
      pos i - ringSign n (adv i) ∧
    pos i + ringSign n (adv i) ≠ pos i - ringSign n (adv i) := by
  obtain ⟨_, _, hlooks, hmove, hother⟩ :=
    native_rc2_doubt hn d pos hinj adv i g hview hpos heq hne
  exact ⟨hlooks, hmove, hother, opposite_destinations_ne hn pos adv i⟩

end MobilityMatters.Variants.ObliviousExploration.CorrectedThree
