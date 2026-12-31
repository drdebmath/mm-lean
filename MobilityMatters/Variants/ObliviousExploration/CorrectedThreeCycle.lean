module

public import MobilityMatters.Variants.ObliviousExploration.CorrectedThreeProgress

@[expose] public section

/-!
# Native legitimate-cycle geometry for the corrected three-robot program

The geometry here uses the actual full native count view and actual native
round engine. It does not assume a gap-word/native simulation. The source's
legitimate cycle has just one physically moving robot at each stage; three
moves translate the whole configuration by one node.

The canonical frame is used to establish the native cycle below. Extending
the cycle to every frame/scheduler, and establishing that every ASYNC initial
state reaches it with coherent pending moves, are done downstream
(`CorrectedThreeFairCycle`, `CorrectedThreeConvergence`, `CorrectedThreeSource`).
This file alone is not the arbitrary-start source upper bound.

**Survey linkage (artifact audit, hub task 335, 21 Nov 2026).** Classification (b), supporting lemma file of the corrected three-robot exclusive perpetual exploration chain. The chain ends in `CorrectedThreeSource.correctedThree_sourceTask`, which is used by `Survey.ObliviousExploration.GeneratedRing.correctedThree_solves` and `exclusive_met`. Those prove `Survey.ObliviousExploration.GeneratedRingUpper.berard_generated`, i.e. record `oblivious-exploration/ring-exclusive-perpetual/result/Berard2016Formal` (`Claims.oblivious_exploration.obligation_Berard2016Formal_ring_exclusive_perpetual_1`), and `blin_generated`, i.e. record `.../result/Blin2010Exclusive` (`obligation_Blin2010Exclusive_ring_exclusive_perpetual_0`). They are also the non-vacuity witness of the Blin lower-bound rows in `GeneratedRing`. It is imported by `CorrectedThreeEnabled`, `CorrectedThreeNativeGap` and `CorrectedThreeExecution`.
-/

namespace MobilityMatters.Variants.ObliviousExploration.CorrectedThree

open Classical MobilityMatters.Common MobilityMatters.Assemble.GraphRobots

def Gaps.rotate {n : ℕ} (g : Gaps n) : Gaps n :=
  ⟨g.middle, g.last, g.first, by have := g.total; omega⟩

/-- Ordered physical positions realizing a rooted triple of empty gaps. -/
def positions {n : ℕ} (g : Gaps n) (base : ZMod n) : Fin 3 → ZMod n :=
  ![base, base + ((g.first+1 : ℕ) : ZMod n),
    base + ((g.first+g.middle+2 : ℕ) : ZMod n)]

/-- Raw gap changes of one physical clockwise/counterclockwise move. Native
transport proves that an enabled command has the required adjacent free node. -/
def moveTriple (a b c : ℕ) (i : Fin 3) (cmd : RingStep) : ℕ × ℕ × ℕ :=
  match i, cmd with
  | _, .stay => (a,b,c)
  | ⟨0, _⟩, .forward => (a-1,b,c+1)
  | ⟨0, _⟩, .backward => (a+1,b,c-1)
  | ⟨1, _⟩, .forward => (a+1,b-1,c)
  | ⟨1, _⟩, .backward => (a-1,b+1,c)
  | ⟨2, _⟩, .forward => (a,b+1,c-1)
  | ⟨2, _⟩, .backward => (a,b-1,c+1)

private theorem cast_eq_below {n a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  have hm := (ZMod.natCast_eq_natCast_iff' a b n).mp h
  simpa only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hm

/-- The three physical positions `positions g base` are pairwise distinct: the offsets 0, first+1 and first+middle+2 are distinct nonzero residues because they are all below `n` (the gaps sum to `n-3`). Used to turn counts into occupancy in `ringCount_positions`. -/
theorem positions_injective {n : ℕ} (g : Gaps n) (base : ZMod n) :
    Function.Injective (positions g base) := by
  have ht := g.total
  have hf : ((g.first+1 : ℕ) : ZMod n) ≠ 0 := by
    intro h
    have := cast_eq_below (by omega : g.first+1<n) (by omega : 0<n) (by simpa using h)
    omega
  have hs : ((g.first+g.middle+2 : ℕ) : ZMod n) ≠ 0 := by
    intro h
    have := cast_eq_below (by omega : g.first+g.middle+2<n) (by omega : 0<n)
      (by simpa using h)
    omega
  have hfs : ((g.first+1 : ℕ) : ZMod n) ≠ ((g.first+g.middle+2 : ℕ) : ZMod n) := by
    intro h
    have := cast_eq_below (by omega : g.first+1<n)
      (by omega : g.first+g.middle+2<n) h
    omega
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp_all [positions, eq_comm]

/-- In an exclusive placement a node has count one exactly when it is occupied. -/
theorem ringCount_injective {n k : ℕ} (pos : Fin k → ZMod n)
    (hi : Function.Injective pos) (y : ZMod n) :
    ringCount pos y = if ∃ i, pos i = y then 1 else 0 := by
  by_cases h : ∃ i, pos i = y
  · obtain ⟨i, he⟩ := h
    have hf : Finset.univ.filter (fun j => pos j = y) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hj
        exact hi (hj.trans he.symm)
      · rintro rfl
        exact he
    have hex : ∃ j, pos j=y := ⟨i, he⟩
    simp only [ringCount, hf, Finset.card_singleton, ite_eq_left hex]
  · have hf : Finset.univ.filter (fun j => pos j = y) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      exact h ⟨j, (Finset.mem_filter.mp hj).2⟩
    simp only [ringCount, hf, Finset.card_empty, ite_eq_right h]

/-- The actual count implementation agrees with the decoded rooted reading. -/
theorem ringCount_positions {n : ℕ} (g : Gaps n) (base x : ZMod n) :
    ringCount (positions g base) (base+x) = reading g x := by
  rw [ringCount_injective _ (positions_injective g base)]
  have he : (∃ i, positions g base i = base+x) ↔
      x = 0 ∨ x = ((g.first+1 : ℕ) : ZMod n) ∨
        x = ((g.first+g.middle+2 : ℕ) : ZMod n) := by
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · have hc : base+0=base+x := by simpa [positions] using hi
        exact Or.inl (add_left_cancel hc).symm
      · have hc : base+((g.first+1 : ℕ) : ZMod n)=base+x := by
          simpa [positions] using hi
        exact Or.inr (Or.inl (add_left_cancel hc).symm)
      · have hc : base+((g.first+g.middle+2 : ℕ) : ZMod n)=base+x := by
          simpa [positions] using hi
        exact Or.inr (Or.inr (add_left_cancel hc).symm)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp [positions]⟩
      · exact ⟨1, by simp [positions]⟩
      · exact ⟨2, by simp [positions]⟩
  simp only [he, reading]

/-- Anonymous relabeling of the three engine indices leaves every count unchanged. -/
theorem ringCount_permute {n : ℕ} (pos : Fin 3 → ZMod n)
    (σ : Equiv.Perm (Fin 3)) (y : ZMod n) :
    ringCount (fun i => pos (σ i)) y = ringCount pos y := by
  unfold ringCount
  apply Finset.card_bij (fun i _ => σ i)
  · intro i hi
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi
  · intro i _ j _ hij
    exact σ.injective hij
  · intro j hj
    refine ⟨σ.symm j, ?_, by simp⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, σ.apply_symm_apply] using hj

def rotateIndex : Equiv.Perm (Fin 3) where
  toFun := ![1, 2, 0]
  invFun := ![2, 0, 1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- Re-rooting at the second robot: the positions of the rotated gap triple `g.rotate`, based at robot 1 of `g`, are those of `g` with the three engine indices cyclically relabelled by `rotateIndex`. Uses that the three gaps close the ring (sum is 0 in `ZMod n`). -/
theorem positions_rotate {n : ℕ} (g : Gaps n) (base : ZMod n) :
    positions g.rotate (positions g base 1) = fun i => positions g base (rotateIndex i) := by
  have hsum : ((g.first+g.middle+g.last+3 : ℕ) : ZMod n) = 0 := by
    rw [g.total]
    simp
  push_cast at hsum
  funext i
  fin_cases i
  · rfl
  · simp [positions, Gaps.rotate, rotateIndex]
    ring
  · simp [positions, Gaps.rotate, rotateIndex]
    linear_combination hsum

/-- Re-rooting at the third robot: positions of `g.rotate.rotate` based at robot 2 of `g` equal those of `g` relabelled by `rotateIndex` applied twice. Follows from `positions_rotate` used twice. -/
theorem positions_rotate_twice {n : ℕ} (g : Gaps n) (base : ZMod n) :
    positions g.rotate.rotate (positions g base 2) =
      fun i => positions g base (rotateIndex (rotateIndex i)) := by
  have hroot : positions g.rotate (positions g base 1) 1 = positions g base 2 := by
    rw [positions_rotate]
    rfl
  rw [← hroot, positions_rotate, positions_rotate]

def rootedGaps {n : ℕ} (g : Gaps n) (i : Fin 3) : Gaps n :=
  ![g, g.rotate, g.rotate.rotate] i

/-- The native count view of the placement `positions g base`, read from robot `i`, is the rooted reading of the gap triple `rootedGaps g i` (`g` rotated `i` times). Combines `ringCount_positions` with anonymous index relabelling (`ringCount_permute`) and the two rotation lemmas; it is the key step of `nativeLook`. -/
theorem ringCount_rooted {n : ℕ} (g : Gaps n) (base : ZMod n) (i : Fin 3) (x : ZMod n) :
    ringCount (positions g base) (positions g base i+x) = reading (rootedGaps g i) x := by
  fin_cases i
  · exact ringCount_positions g base x
  · rw [← ringCount_permute (positions g base) rotateIndex]
    rw [← positions_rotate]
    exact ringCount_positions g.rotate _ x
  · rw [← ringCount_permute (positions g base) (rotateIndex.trans rotateIndex)]
    change ringCount (fun j => positions g base (rotateIndex (rotateIndex j))) _ = _
    rw [← positions_rotate_twice]
    exact ringCount_positions g.rotate.rotate _ x

/-- A native configuration, without lights or private memory. -/
def configuration {n : ℕ} (g : Gaps n) (base : ZMod n) :
    Configuration (obliviousRingSystem n 3 .strong) Unit :=
  fun i => ((positions g base i, ()), ())

/-- Native full views in the canonical orientation, at every robot. -/
theorem nativeLook {n : ℕ} (g : Gaps n) (base : ZMod n) (i : Fin 3) :
    (obliviousRingSystem n 3 .strong).look (fun _ => true)
      (fun j => (configuration g base j).1) i = reading (rootedGaps g i) := by
  funext x
  change ringCount (positions g base) (positions g base i+ringSign n true*x) = _
  simpa only [ringSign, one_mul] using ringCount_rooted g base i x

def legitimateGaps (n : ℕ) (hn : 10 ≤ n) (phase : Fin 3) : Gaps n :=
  match phase with
  | ⟨0, _⟩ => ⟨0, 2, n-5, by omega⟩
  | ⟨1, _⟩ => ⟨1, 2, n-6, by omega⟩
  | ⟨2, _⟩ => ⟨0, 3, n-6, by omega⟩

private theorem maximal_zero_stays (n b c : ℕ) (hn : 10≤n) (hb : 3≤b) :
    maximalRule n 0 b c = .stay := by
  simp [maximalRule, show ¬n<10 by omega, show b≠2 by omega,
    show b≠0 by omega, show b≠1 by omega]

private theorem maximal_two_stays (n b c : ℕ) (hn : 10≤n) (hb : b≤1) (hc : 4≤c) :
    maximalRule n 2 b c = .stay := by
  simp [maximalRule, show ¬n<10 by omega, show ¬c<b by omega,
    show 2≠c by omega]

private theorem maximal_one_stays (n c : ℕ) (hn : 10≤n) (hc : 4≤c) :
    maximalRule n 1 2 c = .stay := by
  simp [maximalRule, show ¬n<10 by omega, show c≠2 by omega,
    show ¬c<2 by omega, show 1≠c by omega]

/-- At each legitimate stage exactly the corresponding robot moves one node
backward; every other robot computes stay from its actual full native view. -/
theorem legitimate_actions (n : ℕ) (hn : 10 ≤ n) (phase i : Fin 3) :
    compute n (reading (rootedGaps (legitimateGaps n hn phase) i)) =
      if i=phase then .backward else .stay := by
  rw [compute_reading]
  fin_cases phase <;> fin_cases i
  · change orientedRule n 0 2 (n-5) = .backward
    exact legitimate_rule_L1 n hn
  · change orientedRule n 2 (n-5) 0 = .stay
    simp only [orientedRule, ite_eq_right (by decide : ¬(2:ℕ)≤0),
      maximal_zero_stays n (n-5) 2 hn (by omega), flipStep]
  · change orientedRule n (n-5) 0 2 = .stay
    simp only [orientedRule, ite_eq_right (show ¬n-5≤2 by omega),
      maximal_two_stays n 0 (n-5) hn (by decide) (by omega), flipStep]
  · change orientedRule n 1 2 (n-6) = .stay
    simp only [orientedRule, ite_eq_left (show 1≤n-6 by omega),
      maximal_one_stays n (n-6) hn (by omega)]
  · change orientedRule n 2 (n-6) 1 = .backward
    have h : maximalRule n 1 (n-6) 2 = .forward := by
      simpa only [orientedRule, ite_eq_left (by decide : (1:ℕ)≤2)] using
        legitimate_rule_L2 n hn
    simp only [orientedRule, ite_eq_right (by decide : ¬(2:ℕ)≤1), h, flipStep]
  · change orientedRule n (n-6) 1 2 = .stay
    simp only [orientedRule, ite_eq_right (show ¬n-6≤2 by omega),
      maximal_two_stays n 1 (n-6) hn (by decide) (by omega), flipStep]
  · change orientedRule n 0 3 (n-6) = .stay
    simp only [orientedRule, ite_eq_left (Nat.zero_le _),
      maximal_zero_stays n 3 (n-6) hn (by decide)]
  · change orientedRule n 3 (n-6) 0 = .stay
    simp only [orientedRule, ite_eq_right (by decide : ¬(3:ℕ)≤0),
      maximal_zero_stays n (n-6) 3 hn (by omega), flipStep]
  · change orientedRule n (n-6) 0 3 = .backward
    have h : maximalRule n 3 0 (n-6) = .forward := by
      simpa only [orientedRule, ite_eq_left (show 3≤n-6 by omega)] using
        legitimate_rule_L3 n hn
    simp only [orientedRule, ite_eq_right (show ¬n-6≤3 by omega), h, flipStep]

end MobilityMatters.Variants.ObliviousExploration.CorrectedThree
