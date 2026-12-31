module

public import MobilityMatters.Survey.ObliviousExploration.PeriodicControl
public import MobilityMatters.Survey.ObliviousExploration.Goal

@[expose] public section

/-! Geometric safety facts for the shared-offset execution controlled by
`PeriodicControl`.  The phase is deliberately arbitrary: these facts do not assume
that the robots' common state is memoryless. -/
namespace MobilityMatters.Survey.ObliviousExploration.PeriodicSafety

open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ObliviousExploration.PeriodicControl

variable {ι : Type*} (n : ℕ)

/-- Positions obtained by translating an injective base placement by the same offset. -/
def positions (base : ι → ZMod n) (phase : ℕ → Bool) (t : ℕ) : ι → ZMod n :=
  fun i => base i + offset n (phase t)

/-- A common translation preserves the distinctness of all robots' nodes. -/
theorem positions_injective {base : ι → ZMod n} {phase : ℕ → Bool} {t : ℕ}
    (hbase : Function.Injective base) : Function.Injective (positions n base phase t) := by
  intro i j hij
  apply hbase
  exact add_right_cancel hij

/-- The translated configuration has no multiplicity. -/
theorem positions_ne {base : ι → ZMod n} {phase : ℕ → Bool} {t : ℕ}
    (hbase : Function.Injective base) {i j : ι} (hij : i ≠ j) :
    positions n base phase t i ≠ positions n base phase t j := by
  intro h
  exact hij (positions_injective n hbase h)

/-- The common displacement from one round to the next is one of `-1`, `0`, `1`. -/
theorem common_displacement_cases (phase : ℕ → Bool) (t : ℕ) :
    ∃ d : ZMod n, (d = 0 ∨ d = 1 ∨ d = -1) ∧
      ∀ (base : ι → ZMod n) (i : ι),
        positions n base phase (t + 1) i = positions n base phase t i + d := by
  cases hp : phase t <;> cases hq : phase (t + 1)
  · refine ⟨0, Or.inl rfl, ?_⟩; intro base i; simp [positions, offset, hp, hq]
  · refine ⟨1, Or.inr (Or.inl rfl), ?_⟩; intro base i; simp [positions, offset, hp, hq]
  · refine ⟨-1, Or.inr (Or.inr rfl), ?_⟩; intro base i; simp [positions, offset, hp, hq]
  · refine ⟨0, Or.inl rfl, ?_⟩; intro base i; simp [positions, offset, hp, hq]

/-- Each robot is confined forever to its base node and its clockwise neighbour. -/
theorem confined (base : ι → ZMod n) (phase : ℕ → Bool) (t : ℕ) (i : ι) :
    positions n base phase t i = base i ∨ positions n base phase t i = base i + 1 := by
  cases h : phase t <;> simp [positions, offset, h]

/-- Two steps are nonzero on a ring of at least three nodes. The divisibility
lemma is applied explicitly to the natural cast, avoiding rewrite matching
between numeral notation and `Nat.cast`. -/
theorem two_ne_zero (hn : 3 ≤ n) : (2 : ZMod n) ≠ 0 := by
  intro hz
  have hdiv : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp
    (by simpa only [Nat.cast_ofNat] using hz)
  have hle : n ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) hdiv
  omega

private theorem one_ne_two (hn : 3 ≤ n) : (1 : ZMod n) ≠ 2 := by
  intro heq
  have hmod : 1 % n = 2 % n := (ZMod.natCast_eq_natCast_iff' 1 2 n).mp
    (by simpa only [Nat.cast_one, Nat.cast_ofNat] using heq)
  have h1 : 1 < n := by omega
  have h2 : 2 < n := by omega
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
  omega

/-- Distinct robots never exchange their two occupied nodes in opposite
directions between consecutive rounds. A common displacement of one step would
force two steps to be zero; zero displacement would force a collision already
present in the injective base placement. -/
theorem no_opposite_exchange (hn : 3 ≤ n) {base : ι → ZMod n}
    (hbase : Function.Injective base) (phase : ℕ → Bool) (t : ℕ)
    {i j : ι} (hij : i ≠ j) :
    ¬ (positions n base phase (t + 1) i = positions n base phase t j ∧
      positions n base phase (t + 1) j = positions n base phase t i) := by
  rintro ⟨hi, hj⟩
  obtain ⟨d, hd, hmove⟩ := common_displacement_cases n phase t
  have hi' : positions n base phase t i + d = positions n base phase t j :=
    (hmove base i).symm.trans hi
  have hj' : positions n base phase t j + d = positions n base phase t i :=
    (hmove base j).symm.trans hj
  have hsum : d + d = 0 := by
    apply add_left_cancel (a := positions n base phase t i)
    calc
      positions n base phase t i + (d + d) =
          (positions n base phase t i + d) + d := (add_assoc _ _ _).symm
      _ = positions n base phase t j + d := congrArg (fun x => x + d) hi'
      _ = positions n base phase t i + 0 := by simpa only [add_zero] using hj'
  rcases hd with hd | hd | hd
  · subst d
    exact positions_ne n hbase hij (by simpa only [add_zero] using hi')
  · subst d
    exact two_ne_zero n hn (by simpa only [one_add_one_eq_two] using hsum)
  · subst d
    apply two_ne_zero n hn
    calc
      (2 : ZMod n) = -((-1 : ZMod n) + (-1)) := by ring
      _ = -0 := congrArg (fun x : ZMod n => -x) hsum
      _ = 0 := neg_zero

/-- On a ring of at least three nodes, the node two steps past a robot's base is
never visited by that robot, for any choice of the shared Boolean phase. -/
theorem base_two_never_visited (hn : 3 ≤ n) (base : ι → ZMod n)
    (phase : ℕ → Bool) (i : ι) (t : ℕ) :
    positions n base phase t i ≠ base i + 2 := by
  rcases confined n base phase t i with h | h
  · intro heq
    have h02 : (0 : ZMod n) = 2 := by
      apply add_left_cancel (a := base i)
      simpa only [add_zero] using h.symm.trans heq
    exact two_ne_zero n hn h02.symm
  · intro heq
    have h12 : (1 : ZMod n) = 2 := add_left_cancel (h.symm.trans heq)
    exact one_ne_two n hn h12

/-- A native strong-multiplicity ring execution with these actual positions
cannot meet the source exclusive-perpetual goal, regardless of its private state
space or the supplied exclusivity proposition. The contradiction uses one
robot's infinitely-often requirement at its own unvisited node. -/
theorem not_exclusivePerpetualGoal_of_positions {k : ℕ} {S : Type*}
    (hn : 3 ≤ n) (hk : 0 < k)
    (alg : Common.Algorithm (obliviousRingSystem n k .strong) S)
    (e : Common.Execution (obliviousRingSystem n k .strong) alg)
    (base : Fin k → ZMod n) (phase : ℕ → Bool)
    (hpos : ∀ t i, (e.conf t i).1.1 = positions n base phase t i)
    (Excl : Prop) :
    ¬ MobilityMatters.Survey.ObliviousExploration.ExclusivePerpetualGoal e.conf Excl := by
  intro hgoal
  let i : Fin k := ⟨0, hk⟩
  have hinf := hgoal.1
  obtain ⟨t, _ht, hon⟩ := hinf i (base i + 2) 0
  change (e.conf t i).1.1 = base i + 2 at hon
  rw [hpos t i] at hon
  exact base_two_never_visited n hn base phase i t hon

end MobilityMatters.Survey.ObliviousExploration.PeriodicSafety
