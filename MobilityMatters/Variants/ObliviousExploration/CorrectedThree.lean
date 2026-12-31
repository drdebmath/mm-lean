module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.RingWholeView.System

@[expose] public section

/-!
# The corrected three-robot exclusive-exploration rule table

Source: Bérard et al., *Formal Verification of Mobile Robot Protocols*, 2016,
Section 7.2, Table 7 (printed pp. 20--21), with the corrected RC5 in Section 7.3
(printed p. 22). The local PDF and Blin et al.'s 2010 report were read separately.

The source's maximal multiplicity reading is represented by the lexicographically
smaller rooted empty-gap triple: it is the direction with the nearer occupied
node first. With three exclusive robots, comparing the first and last gaps is
sufficient. Equal gaps mean a symmetric view, and the source's Doubt action is
implemented by the direction supplied by the adversary.

The program is a total function of the actual anonymous full count view. It has
no identifiers, lights, private state, common chirality or distinguished start.
The native task and the correctness proof are in the downstream modules listed below.

| source statement | Lean item | status |
|---|---|---|
| maximal rooted observation | `Gaps`, `reading`, `orientedRule` | DEFINED; reading uniqueness proved |
| Table 7, RL1--RL3 and RC1--RC4 | `maximalRule` | DEFINED as the exact source guards |
| Section 7.3, corrected RC5 | `maximalRule` | DEFINED: the paired robot moves, not the isolated robot |
| actual native full-view program | `program` | DEFINED |
| legitimate three-move cycle, Theorem 2 | rule equations below; native cycle in `CorrectedThreeCycle`, `CorrectedThreeFairCycle` | table equations here; cycle PROVED downstream |
| arbitrary-start convergence, Theorem 3 | `CorrectedThreeConvergence`, `CorrectedThreeSource.correctedThree_sourceTask` | PROVED downstream over every fair simultaneous asynchronous phase schedule (`RingAsyncBatches.Task`) |

No generated survey upper bound or source correctness theorem is discharged here.
In particular, success against fresh SSYNC snapshots cannot certify the source's
ASYNC theorem, and safety must be a postcondition rather than a run filter.

**Survey linkage (artifact audit, hub task 335, 21 Nov 2026).** Classification (b), supporting lemma file of the corrected three-robot exclusive perpetual exploration chain. The chain ends in `CorrectedThreeSource.correctedThree_sourceTask`, which is used by `Survey.ObliviousExploration.GeneratedRing.correctedThree_solves` and `exclusive_met`. Those prove `Survey.ObliviousExploration.GeneratedRingUpper.berard_generated`, i.e. record `oblivious-exploration/ring-exclusive-perpetual/result/Berard2016Formal` (`Claims.oblivious_exploration.obligation_Berard2016Formal_ring_exclusive_perpetual_1`), and `blin_generated`, i.e. record `.../result/Blin2010Exclusive` (`obligation_Blin2010Exclusive_ring_exclusive_perpetual_0`). They are also the non-vacuity witness of the Blin lower-bound rows in `GeneratedRing`. It is imported by `CorrectedThreeProgress` and `CorrectedThreeExecutable`.
-/

namespace MobilityMatters.Variants.ObliviousExploration.CorrectedThree

open MobilityMatters
open MobilityMatters.Assemble.GraphRobots
open Classical

/-- Rooted clockwise empty gaps of three exclusive robots. -/
structure Gaps (n : ℕ) where
  first : ℕ
  middle : ℕ
  last : ℕ
  total : first + middle + last + 3 = n

@[ext] theorem Gaps.ext {n : ℕ} {g h : Gaps n}
    (ha : g.first = h.first) (hb : g.middle = h.middle) (hc : g.last = h.last) : g = h := by
  cases g
  cases h
  simp_all

def Gaps.reverse {n : ℕ} (g : Gaps n) : Gaps n :=
  ⟨g.last, g.middle, g.first, by have := g.total; omega⟩

/-- The full native multiplicity reading, rooted at the first robot. -/
noncomputable def reading {n : ℕ} (g : Gaps n) : RingView n :=
  fun x => if x = 0 ∨ x = ((g.first + 1 : ℕ) : ZMod n) ∨
    x = ((g.first + g.middle + 2 : ℕ) : ZMod n) then 1 else 0

private theorem natCast_injective_below {n a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  have hm := (ZMod.natCast_eq_natCast_iff' a b n).mp h
  simpa only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hm

private theorem first_pos {n : ℕ} (g : Gaps n) : 0 < g.first + 1 := by omega
private theorem first_lt {n : ℕ} (g : Gaps n) : g.first + 1 < n := by
  have := g.total
  omega
private theorem second_lt {n : ℕ} (g : Gaps n) : g.first + g.middle + 2 < n := by
  have := g.total
  omega

private theorem first_le_of_reading_eq {n : ℕ} (g h : Gaps n)
    (he : reading g = reading h) : h.first ≤ g.first := by
  have hval := congrFun he ((g.first + 1 : ℕ) : ZMod n)
  have hm : ((g.first + 1 : ℕ) : ZMod n) = 0 ∨
      ((g.first + 1 : ℕ) : ZMod n) = ((h.first + 1 : ℕ) : ZMod n) ∨
      ((g.first + 1 : ℕ) : ZMod n) = ((h.first + h.middle + 2 : ℕ) : ZMod n) := by
    by_contra hn
    change (if ((g.first + 1 : ℕ) : ZMod n) = 0 ∨
      ((g.first + 1 : ℕ) : ZMod n) = ((g.first + 1 : ℕ) : ZMod n) ∨
      ((g.first + 1 : ℕ) : ZMod n) = ((g.first + g.middle + 2 : ℕ) : ZMod n)
      then (1 : ℕ) else 0) = (if _ then 1 else 0) at hval
    rw [ite_eq_left (Or.inr (Or.inl rfl)), ite_eq_right hn] at hval
    norm_num at hval
  rcases hm with hz | hf | hs
  · have hz' : g.first + 1 = 0 :=
      natCast_injective_below (first_lt g) (by have := h.total; omega) (by simpa using hz)
    omega
  · have hf' := natCast_injective_below (first_lt g) (first_lt h) hf
    omega
  · have hs' := natCast_injective_below (first_lt g) (second_lt h) hs
    omega

/-- A valid three-robot full reading determines its rooted gap triple uniquely. -/
theorem reading_injective {n : ℕ} : Function.Injective (@reading n) := by
  intro g h he
  have ha : g.first = h.first := by
    have hle := first_le_of_reading_eq g h he
    have hge := first_le_of_reading_eq h g he.symm
    omega
  have hval := congrFun he ((g.first + g.middle + 2 : ℕ) : ZMod n)
  have hm : ((g.first + g.middle + 2 : ℕ) : ZMod n) = 0 ∨
      ((g.first + g.middle + 2 : ℕ) : ZMod n) = ((h.first + 1 : ℕ) : ZMod n) ∨
      ((g.first + g.middle + 2 : ℕ) : ZMod n) =
        ((h.first + h.middle + 2 : ℕ) : ZMod n) := by
    by_contra hn
    change (if ((g.first + g.middle + 2 : ℕ) : ZMod n) = 0 ∨
      ((g.first + g.middle + 2 : ℕ) : ZMod n) = ((g.first + 1 : ℕ) : ZMod n) ∨
      ((g.first + g.middle + 2 : ℕ) : ZMod n) =
        ((g.first + g.middle + 2 : ℕ) : ZMod n)
      then (1 : ℕ) else 0) = (if _ then 1 else 0) at hval
    rw [ite_eq_left (Or.inr (Or.inr rfl)), ite_eq_right hn] at hval
    norm_num at hval
  have hb : g.middle = h.middle := by
    rcases hm with hz | hf | hs
    · have hz' : g.first + g.middle + 2 = 0 :=
        natCast_injective_below (second_lt g) (by have := h.total; omega) (by simpa using hz)
      omega
    · have hf' := natCast_injective_below (second_lt g) (first_lt h) hf
      omega
    · have hs' := natCast_injective_below (second_lt g) (second_lt h) hs
      omega
  apply Gaps.ext ha hb
  have hg := g.total
  have hh := h.total
  omega

/-- Decode a valid rooted full view; malformed/tower views have no gap triple.
The decoding inspects only the local native view, not the global configuration. -/
noncomputable def decode (n : ℕ) (v : RingView n) : Option (Gaps n) :=
  if h : ∃ g : Gaps n, reading g = v then some (Classical.choose h) else none

@[simp] theorem decode_reading {n : ℕ} (g : Gaps n) : decode n (reading g) = some g := by
  have he : ∃ h : Gaps n, reading h = reading g := ⟨g, rfl⟩
  unfold decode
  rw [dite_eq_left he]
  congr 1
  exact reading_injective (Classical.choose_spec he)

def flipStep : RingStep → RingStep
  | .stay => .stay
  | .forward => .backward
  | .backward => .forward

@[simp] theorem flipStep_flipStep (a : RingStep) : flipStep (flipStep a) = a := by
  cases a <;> rfl

/-- Table 7 in the maximal observation, with the corrected RC5.
`forward` in RC2 implements Doubt: the two readings are equal, so the scheduler's
chosen orientation determines the physical direction. -/
def maximalRule (n a b c : ℕ) : RingStep :=
  if n < 10 then .stay
  else if a = 0 ∧ b = 2 ∧ c = n - 5 then .backward -- RL1
  else if (a = 1 ∧ b = n - 6 ∧ c = 2) ∨ -- RL2
      (a = 3 ∧ b = 0 ∧ c = n - 6) ∨ -- RL3
      (4 ≤ a ∧ b = 0 ∧ a < c) ∨ -- RC1
      (0 < a ∧ a < c ∧ c < b ∧ ¬ (a = 1 ∧ c = 2)) then .forward -- RC3
  else if 0 < a ∧ a = c ∧ a ≠ b then .forward -- RC2
  else if (a = 0 ∧ b = 0 ∧ c = n - 3) ∨ -- RC4
      (a = 0 ∧ b = 1 ∧ c = n - 4) then .backward -- corrected RC5
  else .stay

/-- Interpret the source maximal reading in the orientation of the native view. -/
def orientedRule (n a b c : ℕ) : RingStep :=
  if a ≤ c then maximalRule n a b c else flipStep (maximalRule n c b a)

noncomputable def compute (n : ℕ) (v : RingView n) : RingStep :=
  match decode n v with
  | none => .stay
  | some g => orientedRule n g.first g.middle g.last

/-- One uniform oblivious native full-view program, with three robots.
The designated placement is unused by tower-free-start task quantification. -/
noncomputable def program : ObliviousRingProgram where
  robots := 3
  initPos := fun _ _ _ => 0
  compute := compute

@[simp] theorem program_agents : program.robots = 3 := rfl

/-- The native program applies exactly the source table on every valid full reading. -/
theorem compute_reading {n : ℕ} (g : Gaps n) :
    compute n (reading g) = orientedRule n g.first g.middle g.last := by
  simp [compute]

theorem legitimate_rule_L1 (n : ℕ) (hn : 10 ≤ n) :
    orientedRule n 0 2 (n - 5) = .backward := by
  simp [orientedRule, maximalRule, show ¬ n < 10 by omega]

theorem legitimate_rule_L2 (n : ℕ) (hn : 10 ≤ n) :
    orientedRule n 1 (n - 6) 2 = .forward := by
  simp [orientedRule, maximalRule, show ¬ n < 10 by omega]

theorem legitimate_rule_L3 (n : ℕ) (hn : 10 ≤ n) :
    orientedRule n 3 0 (n - 6) = .forward := by
  simp [orientedRule, maximalRule, show ¬ n < 10 by omega,
    show 3 ≤ n - 6 by omega]

/-- Corrected RC5 selects the paired robot whose maximal rooted gaps are
`(0,1,n-4)`, in contrast to the original isolated-robot guard `(1,0,n-4)`. -/
theorem corrected_RC5_rule (n : ℕ) (hn : 10 ≤ n) :
    orientedRule n 0 1 (n - 4) = .backward := by
  simp [orientedRule, maximalRule, show ¬ n < 10 by omega]

theorem old_RC5_robot_stays (n : ℕ) (hn : 10 ≤ n) :
    orientedRule n 1 0 (n - 4) = .stay := by
  simp [orientedRule, maximalRule, show ¬ n < 10 by omega,
    show 1 ≤ n - 4 by omega, show n - 4 ≠ 2 by omega,
    show 1 ≠ n - 4 by omega]

end MobilityMatters.Variants.ObliviousExploration.CorrectedThree
