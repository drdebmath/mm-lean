module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.FairRuns
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseOut
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseSwap
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseThree
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseIn

@[expose] public section

/-!
# Datta et al. (2013), Theorem 3.1, for abstract oblivious robots on a ring

[Datta2013Local] §3.1 (Lemmas 3.1–3.10, Theorem 3.1): no deterministic exploration protocol
explores a ring of `n > 1` nodes with `1 ≤ k < n` oblivious robots of visibility one, starting from
any towerless configuration, under the semi-synchronous scheduler.  This file states the theorem for
an **abstract** robot, in the form the generated rows of `ring-oblivious-async-stop` need
(`Survey/ExplorationLuminous/DattaLower.lean`, through `DattaLower/Bridge.lean`).

**The robots.**  `k` robots on the ring `ZMod n`; the number of robots on a node is `count`.  A
robot activated with the orientation `o` (chosen by the scheduler) reads the numbers of robots on
the node behind it, on its own node and on the node ahead (`dir n o` is the step ahead), and its
rule (`Rule`) says stay (`none`), step back (`some false`) or step ahead (`some true`); `dest` is
where it goes.  This is what an oblivious robot of visibility one with strong multiplicity
detection reads, the frame being the scheduler's.

**The runs.**  In every round the scheduler activates a set of robots and gives each an orientation;
the activated robots move by their rule, read on the positions at the start of the round, and the
others stay (`Run.step`); every robot is activated infinitely often (`Run.fair`).  The robots
**explore the ring and stop** when every node is visited and the positions are eventually constant
(`Run.ExploresStops`).

**The theorem.**  For every rule there is a towerless start (an injective placement) and a run from
it in which the robots do not explore the ring and stop (`datta_abstract`).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.DattaLower.Abstract

/-- A **rule** of an oblivious robot of visibility one: from the numbers of robots on the node
behind it, on its own node and on the node ahead, stay (`none`), step back (`some false`) or step
ahead (`some true`). -/
abbrev Rule : Type := ℕ → ℕ → ℕ → Option Bool

/-- The number of robots on the node `v`. -/
def count {n k : ℕ} (pos : Fin k → ZMod n) (v : ZMod n) : ℕ :=
  (Finset.univ.filter (fun i => pos i = v)).card

/-- The step ahead in the orientation `o`. -/
def dir (n : ℕ) (o : Bool) : ZMod n := if o then 1 else -1

/-- The node the robot `i` moves to when it is activated with the orientation `o`. -/
def dest {n k : ℕ} (R : Rule) (pos : Fin k → ZMod n) (i : Fin k) (o : Bool) : ZMod n :=
  match R (count pos (pos i - dir n o)) (count pos (pos i)) (count pos (pos i + dir n o)) with
  | none => pos i
  | some false => pos i - dir n o
  | some true => pos i + dir n o

/-- A **run** under the semi-synchronous scheduler: the positions in every round, the activated
robots and their orientations; an activated robot moves by its rule, the others stay; every robot is
activated infinitely often. -/
structure Run (R : Rule) (n k : ℕ) where
  /-- the positions in every round -/
  pos : ℕ → Fin k → ZMod n
  /-- the activated robots in every round -/
  act : ℕ → Finset (Fin k)
  /-- the orientations the scheduler gives -/
  orient : ℕ → Fin k → Bool
  /-- the activated robots move by their rule, the others stay -/
  step : ∀ t i, pos (t + 1) i = if i ∈ act t then dest R (pos t) i (orient t i) else pos t i
  /-- every robot is activated infinitely often -/
  fair : ∀ i t, ∃ t' ≥ t, i ∈ act t'

/-- The robots **explore the ring and stop**: every node is visited, and the positions are
eventually constant. -/
def Run.ExploresStops {R : Rule} {n k : ℕ} (r : Run R n k) : Prop :=
  (∀ v : ZMod n, ∃ t i, r.pos t i = v) ∧ ∃ T, ∀ t ≥ T, r.pos t = r.pos T

/-- One round written out (`FairRuns.ringNext`) is the round of `dest`. -/
theorem ringNext_eq {n k : ℕ} (R : Rule) (p : Fin k → ZMod n) (s : Finset (Fin k))
    (o : Fin k → Bool) (i : Fin k) :
    FairRuns.ringNext R p s o i = if i ∈ s then dest R p i (o i) else p i := rfl

/-- The conclusion of the case files, as a run. -/
theorem of_defeats {n k : ℕ} {R : Rule} (h : FairRuns.Defeats n k R) :
    ∃ pos₀ : Fin k → ZMod n, Function.Injective pos₀ ∧
      ∃ r : Run R n k, r.pos 0 = pos₀ ∧ ¬ r.ExploresStops := by
  obtain ⟨pos₀, hinj, pos, act, orient, h0, hstep, hfair, hno⟩ := h
  refine ⟨pos₀, hinj, ⟨pos, act, orient, ?_, hfair⟩, h0, hno⟩
  intro t i
  rw [hstep t, ringNext_eq]

/-- Two natural numbers below `n` with the same residue are equal. -/
theorem natCast_inj_of_lt {n a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  have h' := (ZMod.natCast_eq_natCast_iff' a b n).mp h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'

/-- A robot **alone** (no robot on its node but itself, none on the two neighbouring nodes)
moves by `R 0 1 0`. -/
theorem dest_alone {n k : ℕ} (R : Rule) (p : Fin k → ZMod n) (hinj : Function.Injective p)
    (hiso : ∀ i j, p j ≠ p i + 1 ∧ p j ≠ p i - 1) (i : Fin k) (o : Bool) :
    dest R p i o = match R 0 1 0 with
      | none => p i
      | some false => p i - dir n o
      | some true => p i + dir n o := by
  have h1 : count p (p i) = 1 := by
    unfold count
    rw [Finset.card_eq_one]
    refine ⟨i, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => hinj h, fun h => by rw [h]⟩
  have h0 : ∀ v, (∀ j, p j ≠ v) → count p v = 0 := by
    intro v hv
    unfold count
    rw [Finset.card_eq_zero]
    ext j
    simp [hv j]
  have hb : count p (p i - dir n o) = 0 := by
    apply h0
    intro j
    cases o
    · simpa [dir] using (hiso i j).1
    · simpa [dir] using (hiso i j).2
  have ha : count p (p i + dir n o) = 0 := by
    apply h0
    intro j
    cases o
    · simpa [dir, sub_eq_add_neg] using (hiso i j).2
    · simpa [dir] using (hiso i j).1
  unfold dest
  rw [hb, h1, ha]

/-- **Sparse rings** (`2k ≤ n`): the robots start two nodes apart, so every robot is alone.
If a robot alone stays, nothing ever moves and some node is never visited; otherwise the
scheduler moves all the robots one node ahead in every round, and they stay alone for ever. -/
theorem datta_sparse (n k : ℕ) (hn : 2 ≤ n) (hk : k < n) (hs : 2 * k ≤ n) (R : Rule) :
    ∃ pos₀ : Fin k → ZMod n, Function.Injective pos₀ ∧
      ∃ r : Run R n k, r.pos 0 = pos₀ ∧ ¬ r.ExploresStops := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  let pos₀ : Fin k → ZMod n := fun i => ((2 * i.val : ℕ) : ZMod n)
  have hinj : Function.Injective pos₀ := by
    intro i j h
    have := natCast_inj_of_lt (n := n) (by have := i.isLt; omega) (by have := j.isLt; omega) h
    exact Fin.ext (by omega)
  have hiso : ∀ i j, pos₀ j ≠ pos₀ i + 1 ∧ pos₀ j ≠ pos₀ i - 1 := by
    intro i j
    have hi := i.isLt
    have hj := j.isLt
    constructor
    · intro h
      have h' : ((2 * j.val : ℕ) : ZMod n) = ((2 * i.val + 1 : ℕ) : ZMod n) := by
        simpa [pos₀] using h
      have := natCast_inj_of_lt (n := n) (by omega) (by omega) h'
      omega
    · intro h
      have h' : ((2 * j.val + 1 : ℕ) : ZMod n) = ((2 * i.val : ℕ) : ZMod n) := by
        have : pos₀ j + 1 = pos₀ i := by rw [h]; ring
        simpa [pos₀] using this
      have := natCast_inj_of_lt (n := n) (by omega) (by omega) h'
      omega
  refine ⟨pos₀, hinj, ?_⟩
  -- a node without a robot at the start
  have hmiss : ∃ v : ZMod n, ∀ i, pos₀ i ≠ v := by
    by_contra hall
    push Not at hall
    have hsurj : Function.Surjective pos₀ := hall
    have := Fintype.card_le_of_surjective pos₀ hsurj
    simp [ZMod.card] at this
    omega
  cases hR : R 0 1 0 with
  | none =>
    -- everybody stays
    refine ⟨⟨fun _ => pos₀, fun _ => Finset.univ, fun _ _ => true, ?_, ?_⟩, rfl, ?_⟩
    · intro t i
      simp only [Finset.mem_univ, ite_true]
      rw [dest_alone R pos₀ hinj hiso i true, hR]
    · intro i t
      exact ⟨t, le_refl t, Finset.mem_univ i⟩
    · rintro ⟨hall, -⟩
      obtain ⟨v, hv⟩ := hmiss
      obtain ⟨t, i, hti⟩ := hall v
      exact hv i hti
  | some b =>
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · -- no robot: no node is visited
      subst hk0
      refine ⟨⟨fun _ => pos₀, fun _ => Finset.univ, fun _ _ => true, ?_, ?_⟩, rfl, ?_⟩
      · intro t i
        exact i.elim0
      · intro i
        exact i.elim0
      · rintro ⟨hall, -⟩
        obtain ⟨t, i, -⟩ := hall 0
        exact i.elim0
    · -- everybody moves one node ahead in every round
      have hinjt : ∀ t : ℕ, Function.Injective (fun i => pos₀ i + (t : ZMod n)) :=
        fun t i j h => hinj (add_right_cancel h)
      have hisot : ∀ t : ℕ, ∀ i j, pos₀ j + (t : ZMod n) ≠ pos₀ i + (t : ZMod n) + 1 ∧
          pos₀ j + (t : ZMod n) ≠ pos₀ i + (t : ZMod n) - 1 := by
        intro t i j
        constructor
        · intro h
          exact (hiso i j).1 (by linear_combination h)
        · intro h
          exact (hiso i j).2 (by linear_combination h)
      refine ⟨⟨fun t i => pos₀ i + (t : ZMod n), fun _ => Finset.univ, fun _ _ => b, ?_, ?_⟩,
        ?_, ?_⟩
      · intro t i
        simp only [Finset.mem_univ, ite_true]
        rw [dest_alone R (fun i => pos₀ i + (t : ZMod n)) (hinjt t) (hisot t) i b, hR]
        cases b
        · simp only [dir]
          push_cast
          ring
        · simp only [dir]
          push_cast
          ring
      · intro i t
        exact ⟨t, le_refl t, Finset.mem_univ i⟩
      · funext i
        simp
      · rintro ⟨-, T, hT⟩
        have h := congrFun (hT (T + 1) (Nat.le_succ T)) ⟨0, hk0⟩
        simp only [Nat.cast_add, Nat.cast_one] at h
        have h1 : (1 : ZMod n) = 0 := by linear_combination h
        exact one_ne_zero h1

/-- **[Datta2013Local], Theorem 3.1, for abstract robots**: on a ring of `n ≥ 2` nodes, for every
team of `k < n` robots and every rule, the scheduler has a towerless start and a run from it in which
the robots do not explore the ring and stop. -/
theorem datta_abstract (n k : ℕ) (hn : 2 ≤ n) (hk : k < n) (R : Rule) :
    ∃ pos₀ : Fin k → ZMod n, Function.Injective pos₀ ∧
      ∃ r : Run R n k, r.pos 0 = pos₀ ∧ ¬ r.ExploresStops := by
  by_cases hs : 2 * k ≤ n
  · exact datta_sparse n k hn hk hs R
  have hd : n < 2 * k := by omega
  have h2 : 2 ≤ k := by omega
  apply of_defeats
  by_cases hout : R 1 1 0 = some true ∨ R 0 1 1 = some false
  · exact DenseOut.dense_out n k hk hd R hout
  push Not at hout
  by_cases hM : R 1 1 1 = none
  · by_cases hstay : R 1 1 0 = none ∨ R 0 1 1 = none
    · exact DenseSwap.dense_swap n k hk h2 R (Or.inl ⟨hstay, Or.inr hM⟩)
    · push Not at hstay
      have hX : R 1 1 0 = some false := by
        cases h : R 1 1 0 with
        | none => exact absurd h hstay.1
        | some b => cases b
                    · rfl
                    · exact absurd h hout.1
      have hY : R 0 1 1 = some true := by
        cases h : R 0 1 1 with
        | none => exact absurd h hstay.2
        | some b => cases b
                    · exact absurd h hout.2
                    · rfl
      rcases Nat.lt_or_ge k 3 with h3 | h3
      · exact DenseSwap.dense_swap n k hk h2 R
          (Or.inr (Or.inl ⟨Or.inl hX, Or.inr (by omega)⟩))
      · exact DenseIn.dense_in n k hk hd h3 R hX hY hM
  · by_cases hin : R 1 1 0 = some false ∨ R 0 1 1 = some true
    · exact DenseSwap.dense_swap n k hk h2 R (Or.inr (Or.inl ⟨hin, Or.inl hM⟩))
    · push Not at hin
      have hX : R 1 1 0 = none := by
        cases h : R 1 1 0 with
        | none => rfl
        | some b => cases b
                    · exact absurd h hin.1
                    · exact absurd h hout.1
      have hY : R 0 1 1 = none := by
        cases h : R 0 1 1 with
        | none => rfl
        | some b => cases b
                    · exact absurd h hout.2
                    · exact absurd h hin.2
      rcases Nat.lt_or_ge k 3 with h3 | h3
      · exact DenseSwap.dense_swap n k hk h2 R (Or.inl ⟨Or.inl hX, Or.inl (by omega)⟩)
      · rcases Nat.lt_or_ge k 4 with h4 | h4
        · have hk3 : k = 3 := by omega
          subst hk3
          exact DenseThree.dense_three n hk (by omega) R hX hY hM
        · exact DenseSwap.dense_swap n k hk h2 R (Or.inr (Or.inr ⟨hX, hY, hM, h4⟩))

end MobilityMatters.Survey.ExplorationLuminous.DattaLower.Abstract
