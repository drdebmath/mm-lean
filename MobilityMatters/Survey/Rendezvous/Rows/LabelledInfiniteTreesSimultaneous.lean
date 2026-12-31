module

public import MobilityMatters.Formalization.Bound.Rendezvous.LabelledInfiniteTreesSimultaneous
public import MobilityMatters.Survey.Rendezvous.PathLabelLower
public import MobilityMatters.Techniques.GraphInstances.PathInstance
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rendezvous of labelled agents in trees, simultaneous start: the three rows

The rows of the variant `rendezvous/labelled-infinite-trees-simultaneous` at its generated models
(hub task #6099, after the audit #311).  Source: [Bhagat2024Deterministic] (arXiv, PDF pages).

| source | Lean name | status |
|---|---|---|
| Theorem 3.1, p. 22 (known bound `B` on the labels): time `O(d log B)` | `known_label_bound` | PROVED (finite oriented trees, §4 p. 25) |
| Theorem 3.2, p. 23 (known bound `B` on the distance): time `O(B log L)` | `known_distance_bound` | PROVED (finite oriented trees, §4 p. 25) |
| Theorems 3.1 and 3.2, the generated row | `obligation_Bhagat2024Deterministic_labelled_infinite_trees_simultaneous_0` | PROVED (finite oriented trees) |
| Theorem 3.3, p. 24 (no advice): time `O(d² + log² L)`, the generated row | `obligation_Bhagat2024Deterministic_labelled_infinite_trees_simultaneous_1` | PROVED (finite oriented trees) |
| Theorem 2.2, p. 19, and Corollary 2.3, p. 20: `Ω(z(d))`, `Ω(d log L)`, `Ω(log L)` at `d ≤ 1`, the generated row | `obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_simultaneous_0` | PROVED (finite internally regular trees; the witnesses are paths, internal degree `Δ = 2`) |
| the class of the lower row has an admitted instance | `obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_simultaneous_0_at_model_inhabited` | PROVED |
| Theorem 2.2 for each degree `Δ ≥ 3`, where `z(d)` is exponential in `d` | `InfiniteTreesDegreeLower.degree_row_simultaneous` (`Rows/InfiniteTreesDegreeLower.lean`) | PROVED there (hub task 7361) |
| the same results on infinite trees | none | NOT STATED (the engine has finite graphs only, #310 M4) |

**The upper bounds.**  The program (`climber`) differs from the paper's three algorithms and keeps
their time bounds.  The paper's agents climb and backtrack (`Up-and-Down`); here an agent only
climbs through port `0`, in rounds chosen by its label, and stays at the root.  Stage `i` treats
`N i` label bits; a bit takes four quarters of `R i` rounds, in which the bit `1` climbs in the
quarters `0` and `3`, the bit `0` in the quarters `1` and `2`.  So at a bit in which two labels
differ, the difference of the heights climbed takes every value in `[-R i, R i]`
(`meet_of_bit`), and the agents stand together on their common ancestor or above it
(`common_ancestor`).  The three results are the schedules `(N i, R i) = (log₂ B + 1, 2^i)`,
`(2^i, B)` and `(2^i, 2^i)`.  The register counts rounds and is constant at the root, hence bounded
on every instance.  The constants are `64`, `64` and `256`.

**The lower bound.**  Between the ends of a long path every node looks the same, so the walk of an
agent before a meeting depends on its label only (`sync_lone`).  The block codes of
[Dessmark2006Deterministic] Theorem 3.1 give two labels in `[4^N, 2·4^N)` whose walks stay close
(`exists_close_labels`).  At distance `4N` the agents need more than `N²` rounds, and at distance
`1` more than `N` rounds.  On a path `z(d) ≤ 2d + 1`; the paper calls the case `Δ = 2` of
Theorem 2.2 trivial (p. 19).
-/

namespace MobilityMatters.Survey.Rendezvous.RowsLabelledInfiniteTreesSimultaneous

open MobilityMatters.Formalization MobilityMatters.Assemble MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Schedule
open MobilityMatters.Survey.Rendezvous.Models
open MobilityMatters.Survey.Dispersion.PathInstance
open MobilityMatters.Survey.Rendezvous.PathLabelLower

/-! ## 1. The climbing schedule -/

/-- The number of rounds of stage `i`: `N i` bits, four quarters of `R i` rounds for each bit. -/
def stageLen (N R : ℕ → ℕ) (i : ℕ) : ℕ := N i * (4 * R i)

/-- The first round of stage `i`. -/
def stageStart (N R : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => stageStart N R i + stageLen N R i

/-- The stage of a round, and the round inside the stage. -/
def clock (N R : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | t + 1 =>
    if (clock N R t).2 + 1 < stageLen N R (clock N R t).1 then
      ((clock N R t).1, (clock N R t).2 + 1)
    else ((clock N R t).1 + 1, 0)

/-- The clock after one more round. -/
theorem clock_succ (N R : ℕ → ℕ) (t : ℕ) : clock N R (t + 1) =
    if (clock N R t).2 + 1 < stageLen N R (clock N R t).1 then
      ((clock N R t).1, (clock N R t).2 + 1)
    else ((clock N R t).1 + 1, 0) := rfl

/-- The bit `1` climbs in the quarters `0` and `3`, the bit `0` in the quarters `1` and `2`. -/
def quarterMove (b : Bool) (q : ℕ) : Bool := if q = 0 ∨ q = 3 then b else !b

/-- Whether the agent of label `l` climbs in round `t`. -/
def climbs (N R : ℕ → ℕ) (l t : ℕ) : Bool :=
  quarterMove (l.testBit ((clock N R t).2 / R (clock N R t).1 / 4))
    ((clock N R t).2 / R (clock N R t).1 % 4)

/-- The number of climbing rounds of the label `l` before round `t`. -/
def climbed (mv : ℕ → ℕ → Bool) (l : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => climbed mv l t + if mv l t then 1 else 0

/-- The climbing rounds before stage `i`, the same for every label. -/
def stageBase (N R : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => stageBase N R i + N i * (2 * R i)

/-- The count of climbing rounds is monotone in the round. -/
theorem climbed_mono (mv : ℕ → ℕ → Bool) (l : ℕ) {s t : ℕ} (h : s ≤ t) :
    climbed mv l s ≤ climbed mv l t := by
  induction t with
  | zero => obtain rfl : s = 0 := by omega
            exact le_rfl
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | h'
    · exact le_rfl
    · exact (ih (by omega)).trans (Nat.le_add_right _ _)

/-- Over `m` rounds with the same decision `b` the count grows by `m` or stays. -/
theorem climbed_run (mv : ℕ → ℕ → Bool) (l s : ℕ) (b : Bool) (m : ℕ)
    (h : ∀ r < m, mv l (s + r) = b) :
    climbed mv l (s + m) = climbed mv l s + if b then m else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := ih fun r hr => h r (by omega)
    have h2 := h m (by omega)
    show climbed mv l (s + m) + (if mv l (s + m) then 1 else 0) = _
    rw [h1, h2]
    cases b <;> simp
    omega

section schedule

variable {N R : ℕ → ℕ} (hN : ∀ i, 0 < N i) (hR : ∀ i, 0 < R i)

include hN hR in
/-- Every stage has a round. -/
theorem stageLen_pos (i : ℕ) : 0 < stageLen N R i :=
  Nat.mul_pos (hN i) (Nat.mul_pos (by norm_num) (hR i))

/-- The clock inside a stage, from the clock at its start. -/
theorem clock_in (i : ℕ) (h0 : clock N R (stageStart N R i) = (i, 0)) (r : ℕ)
    (hr : r < stageLen N R i) : clock N R (stageStart N R i + r) = (i, r) := by
  induction r with
  | zero => exact h0
  | succ r ih =>
    have h1 := ih (by omega)
    rw [← Nat.add_assoc, clock_succ, h1]
    simp [hr]

include hN hR in
/-- The clock at the start of a stage. -/
theorem clock_start (i : ℕ) : clock N R (stageStart N R i) = (i, 0) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hp := stageLen_pos hN hR i
    have h1 := clock_in i ih (stageLen N R i - 1) (by omega)
    have e : stageStart N R (i + 1) = (stageStart N R i + (stageLen N R i - 1)) + 1 := by
      show stageStart N R i + stageLen N R i = _
      omega
    rw [e, clock_succ, h1]
    have : ¬ (stageLen N R i - 1 + 1 < stageLen N R i) := by omega
    simp [this]

include hN hR in
/-- The decision in quarter `q` of bit `j` of stage `i`. -/
theorem climbs_eq (l i j q r : ℕ) (hj : j < N i) (hq : q < 4) (hr : r < R i) :
    climbs N R l (stageStart N R i + j * (4 * R i) + q * R i + r) =
      quarterMove (l.testBit j) q := by
  have hlt : j * (4 * R i) + q * R i + r < stageLen N R i := by
    have h1 : (j + 1) * (4 * R i) ≤ N i * (4 * R i) := Nat.mul_le_mul_right _ hj
    have h2 : (q + 1) * R i ≤ 4 * R i := Nat.mul_le_mul_right _ hq
    unfold stageLen
    rw [Nat.add_mul, Nat.one_mul] at h1 h2
    omega
  have hc := clock_in i (clock_start hN hR i) _ hlt
  have hd : (j * (4 * R i) + q * R i + r) / R i = 4 * j + q := by
    have e : j * (4 * R i) + q * R i + r = r + (4 * j + q) * R i := by ring
    rw [e, Nat.add_mul_div_right _ _ (hR i), Nat.div_eq_of_lt hr, Nat.zero_add]
  unfold climbs
  rw [show stageStart N R i + j * (4 * R i) + q * R i + r =
    stageStart N R i + (j * (4 * R i) + q * R i + r) by omega, hc]
  dsimp only
  rw [hd, show (4 * j + q) / 4 = j by omega, show (4 * j + q) % 4 = q by omega]

include hN hR in
/-- The count inside a quarter. -/
theorem climbed_quarter (l i j q r : ℕ) (hj : j < N i) (hq : q < 4) (hr : r ≤ R i) :
    climbed (climbs N R) l (stageStart N R i + j * (4 * R i) + q * R i + r) =
      climbed (climbs N R) l (stageStart N R i + j * (4 * R i) + q * R i) +
        if quarterMove (l.testBit j) q then r else 0 :=
  climbed_run _ _ _ _ _ fun r' hr' => climbs_eq hN hR l i j q r' hj hq (by omega)

include hN hR in
/-- The count in the quarters `0` and `2` of a bit, and at its end. -/
theorem climbed_bit (l i j : ℕ) (hj : j < N i) :
    (∀ r ≤ R i, climbed (climbs N R) l (stageStart N R i + j * (4 * R i) + r) =
        climbed (climbs N R) l (stageStart N R i + j * (4 * R i)) +
          if l.testBit j then r else 0) ∧
      (∀ r ≤ R i, climbed (climbs N R) l (stageStart N R i + j * (4 * R i) + 2 * R i + r) =
        climbed (climbs N R) l (stageStart N R i + j * (4 * R i)) + R i +
          if l.testBit j then 0 else r) ∧
      climbed (climbs N R) l (stageStart N R i + (j + 1) * (4 * R i)) =
        climbed (climbs N R) l (stageStart N R i + j * (4 * R i)) + 2 * R i := by
  have q0 := fun r hr => climbed_quarter hN hR l i j 0 r hj (by norm_num) hr
  have q1 := climbed_quarter hN hR l i j 1 (R i) hj (by norm_num) le_rfl
  have q2 := fun r hr => climbed_quarter hN hR l i j 2 r hj (by norm_num) hr
  have q3 := climbed_quarter hN hR l i j 3 (R i) hj (by norm_num) le_rfl
  generalize hs : stageStart N R i + j * (4 * R i) = s at *
  have e4 : stageStart N R i + (j + 1) * (4 * R i) = s + 3 * R i + R i := by
    rw [← hs]; ring
  have e2 : s + 1 * R i + R i = s + 2 * R i := by ring
  have e3 : s + 2 * R i + R i = s + 3 * R i := by ring
  have q0' := q0 (R i) le_rfl
  have q2' := q2 (R i) le_rfl
  rw [e4]
  rw [e2] at q1
  rw [e3] at q2'
  simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at q0 q0' q1
  cases hb : l.testBit j <;> simp [quarterMove, hb] at q0 q0' q1 q2 q2' q3 ⊢ <;>
    refine ⟨?_, ?_, ?_⟩ <;> (try intro r hr) <;> (try have a0 := q0 r hr) <;>
    (try have a2 := q2 r hr) <;> omega

include hN hR in
/-- At the start of a bit every label has the same count. -/
theorem climbed_bitStart (l i j : ℕ) (h0 : climbed (climbs N R) l (stageStart N R i) =
    stageBase N R i) (hj : j ≤ N i) :
    climbed (climbs N R) l (stageStart N R i + j * (4 * R i)) =
      stageBase N R i + j * (2 * R i) := by
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    rw [(climbed_bit hN hR l i j (by omega)).2.2, ih (by omega)]
    ring

include hN hR in
/-- At the start of a stage every label has the same count. -/
theorem climbed_stageStart (l i : ℕ) :
    climbed (climbs N R) l (stageStart N R i) = stageBase N R i := by
  induction i with
  | zero => rfl
  | succ i ih => exact climbed_bitStart hN hR l i (N i) ih le_rfl

include hN hR in
/-- Two labels that differ in bit `j`: some round of that bit realises the difference `a - b`. -/
theorem meet_of_bit (l₁ l₂ k j a b D : ℕ) (hj : j < N k) (hD : D ≤ R k)
    (hB : D ≤ stageBase N R k) (ha : a ≤ D) (hb : b ≤ D) (h1 : l₁.testBit j = true)
    (h2 : l₂.testBit j = false) :
    ∃ t ≤ stageStart N R (k + 1), ∃ s, climbed (climbs N R) l₁ t = a + s ∧
      climbed (climbs N R) l₂ t = b + s := by
  have b1 := climbed_bitStart hN hR l₁ k j (climbed_stageStart hN hR l₁ k) hj.le
  have b2 := climbed_bitStart hN hR l₂ k j (climbed_stageStart hN hR l₂ k) hj.le
  obtain ⟨p1, r1, -⟩ := climbed_bit hN hR l₁ k j hj
  obtain ⟨p2, r2, -⟩ := climbed_bit hN hR l₂ k j hj
  have hend : stageStart N R k + j * (4 * R k) + 4 * R k ≤ stageStart N R (k + 1) := by
    have h : (j + 1) * (4 * R k) ≤ N k * (4 * R k) := Nat.mul_le_mul_right _ hj
    show _ ≤ stageStart N R k + stageLen N R k
    unfold stageLen
    rw [Nat.add_mul, Nat.one_mul] at h
    omega
  rw [b1] at p1 r1
  rw [b2] at p2 r2
  simp only [h1, h2, ite_true, Bool.false_eq_true, ite_false] at p1 r1 p2 r2
  generalize j * (2 * R k) = z at *
  rcases Nat.le_total b a with hab | hab
  · refine ⟨_, ?_, stageBase N R k + z - b, (p1 (a - b) (by omega)).trans (by omega),
      (p2 (a - b) (by omega)).trans (by omega)⟩
    omega
  · refine ⟨_, ?_, stageBase N R k + z + R k - a, (r1 (b - a) (by omega)).trans (by omega),
      (r2 (b - a) (by omega)).trans (by omega)⟩
    omega

include hN hR in
/-- **The schedule meets**: distinct labels of at most `N (i + 1)` bits realise every pair
`a, b ≤ D` within `8` lengths of stage `i`, when the ranges of the stages `i`, `i + 1` reach `D`. -/
theorem schedule_meet (hg : ∀ i, 2 * stageLen N R i ≤ stageLen N R (i + 1) ∧
      stageLen N R (i + 1) ≤ 4 * stageLen N R i) (l₁ l₂ i a b D : ℕ) (hl : l₁ ≠ l₂)
    (h1 : l₁ < 2 ^ N (i + 1)) (h2 : l₂ < 2 ^ N (i + 1)) (hD : D ≤ R i) (hD' : D ≤ R (i + 1))
    (ha : a ≤ D) (hb : b ≤ D) :
    ∃ t ≤ 8 * stageLen N R i, ∃ s, climbed (climbs N R) l₁ t = a + s ∧
      climbed (climbs N R) l₂ t = b + s := by
  have hS : ∀ i, stageStart N R (i + 1) ≤ 2 * stageLen N R i := by
    intro i
    induction i with
    | zero => show 0 + stageLen N R 0 ≤ _; omega
    | succ i ih =>
      have := (hg i).1
      show stageStart N R (i + 1) + stageLen N R (i + 1) ≤ _
      omega
  have hT : stageStart N R (i + 1 + 1) ≤ 8 * stageLen N R i := by
    have := hS (i + 1)
    have := (hg i).2
    omega
  have hB : D ≤ stageBase N R (i + 1) := by
    have h : 1 * (2 * R i) ≤ N i * (2 * R i) := Nat.mul_le_mul_right _ (hN i)
    show D ≤ stageBase N R i + N i * (2 * R i)
    omega
  obtain ⟨j, hj⟩ : ∃ j, l₁.testBit j ≠ l₂.testBit j := by
    by_contra hc
    exact hl (Nat.eq_of_testBit_eq fun j => by_contra fun hj => hc ⟨j, hj⟩)
  have hjN : j < N (i + 1) := by
    by_contra hc
    have hp : 2 ^ N (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hj (by rw [Nat.testBit_lt_two_pow (h1.trans_le hp), Nat.testBit_lt_two_pow
      (h2.trans_le hp)])
  cases e1 : l₁.testBit j <;> cases e2 : l₂.testBit j
  · exact absurd (e1.trans e2.symm) hj
  · obtain ⟨t, ht, s, hs1, hs2⟩ :=
      meet_of_bit hN hR l₂ l₁ (i + 1) j b a D hjN hD' hB hb ha e2 e1
    exact ⟨t, ht.trans hT, s, hs2, hs1⟩
  · obtain ⟨t, ht, s, hs1, hs2⟩ :=
      meet_of_bit hN hR l₁ l₂ (i + 1) j a b D hjN hD' hB ha hb e1 e2
    exact ⟨t, ht.trans hT, s, hs1, hs2⟩
  · exact absurd (e1.trans e2.symm) hj

include hN hR in
/-- Every label climbs without bound. -/
theorem climbed_unbounded (l n : ℕ) : ∃ t, n ≤ climbed (climbs N R) l t := by
  refine ⟨stageStart N R n, ?_⟩
  rw [climbed_stageStart hN hR]
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have : 0 < N n * (2 * R n) := Nat.mul_pos (hN n) (Nat.mul_pos (by norm_num) (hR n))
    show n + 1 ≤ stageBase N R n + N n * (2 * R n)
    omega

end schedule

/-! ## 2. Climbing in an oriented tree -/

section tree

variable {w : GraphAgentInstance} {r : Fin w.n}

/-- One step toward the root through port `0`; the root is fixed. -/
def up (w : GraphAgentInstance) (r v : Fin w.n) : Fin w.n :=
  if h : 0 < w.D ∧ v ≠ r then w.G.nbr v ⟨0, h.1⟩ else v

/-- The root is fixed. -/
theorem up_root : up w r r = r := by simp [up]

/-- The root stays fixed. -/
theorem up_iter_root (n : ℕ) : (up w r)^[n] r = r := Function.iterate_fixed up_root n

/-- The step of a non-root node: port `0` is valid and starts the path to the root. -/
theorem up_spec (hp : PortsTowardRoot w r) (v : Fin w.n) (hv : v ≠ r) :
    ∃ hD : 0 < w.D, 0 < w.G.degree v ∧ up w r v = w.G.nbr v ⟨0, hD⟩ ∧
      ∃ (h : w.H.Adj v (up w r v)) (tail : w.H.Walk (up w r v) r),
        (SimpleGraph.Walk.cons h tail).IsPath := by
  obtain ⟨⟨p, hpD⟩, hp0, hval, h⟩ := hp v hv
  obtain rfl : p = 0 := hp0
  have e : up w r v = w.G.nbr v ⟨0, hpD⟩ := by simp [up, hv, hpD]
  refine ⟨hpD, hval, e, ?_⟩
  rw [e]
  exact h

/-- After as many steps as the path is long, the agent is at the root. -/
theorem up_iter_path (ht : w.H.IsTree) (hp : PortsTowardRoot w r) (n : ℕ) :
    ∀ (v : Fin w.n) (q : w.H.Walk v r), q.IsPath → q.length = n → (up w r)^[n] v = r := by
  induction n with
  | zero => intro v q _ hl; exact SimpleGraph.Walk.eq_of_length_eq_zero hl
  | succ n ih =>
    intro v q hq hl
    have hv : v ≠ r := by
      rintro rfl
      rw [SimpleGraph.Walk.length_eq_zero_iff.2 (SimpleGraph.Walk.isPath_iff_nil.1 hq)] at hl
      omega
    obtain ⟨-, -, -, h, tail, hP⟩ := up_spec hp v hv
    have he := (ht.existsUnique_path v r).unique hq hP
    rw [he, SimpleGraph.Walk.length_cons] at hl
    rw [Function.iterate_succ_apply]
    exact ih _ tail hP.of_cons (by omega)

/-- Enough steps lead to the root. -/
theorem up_reaches (ht : w.H.IsTree) (hp : PortsTowardRoot w r) (v : Fin w.n) :
    ∃ n, (up w r)^[n] v = r := by
  obtain ⟨q, hq, -⟩ := ht.existsUnique_path v r
  exact ⟨_, up_iter_path ht hp _ v q hq rfl⟩

/-- If the path of the neighbour `u` avoids `v`, then `u` is the step of `v`. -/
theorem up_eq_of_not_mem (ht : w.H.IsTree) (hp : PortsTowardRoot w r) {u v : Fin w.n}
    (h : w.H.Adj v u) (q : w.H.Walk u r) (hq : q.IsPath) (hv : v ∉ q.support) :
    up w r v = u := by
  have hvr : v ≠ r := fun e => hv (e ▸ q.end_mem_support)
  obtain ⟨-, -, -, h', tail, hP⟩ := up_spec hp v hvr
  have he := (ht.existsUnique_path v r).unique hP (hq.cons (h := h) hv)
  have := congrArg (fun z : w.H.Walk v r => z.getVert 1) he
  simpa using this

/-- Of two adjacent nodes, one is the step of the other. -/
theorem up_adj (ht : w.H.IsTree) (hp : PortsTowardRoot w r) {u v : Fin w.n}
    (h : w.H.Adj u v) : up w r u = v ∨ up w r v = u := by
  classical
  obtain ⟨qu, hqu, -⟩ := ht.existsUnique_path u r
  obtain ⟨qv, hqv, -⟩ := ht.existsUnique_path v r
  by_cases hu : u ∈ qv.support
  · by_cases hv : v ∈ qu.support
    · exfalso
      have e1 := (ht.existsUnique_path u r).unique (hqv.dropUntil hu) hqu
      have e2 := (ht.existsUnique_path v r).unique (hqu.dropUntil hv) hqv
      have l1 := congrArg SimpleGraph.Walk.length (qv.take_spec hu)
      have l2 := congrArg SimpleGraph.Walk.length (qu.take_spec hv)
      rw [SimpleGraph.Walk.length_append, e1] at l1
      rw [SimpleGraph.Walk.length_append, e2] at l2
      exact h.ne (SimpleGraph.Walk.eq_of_length_eq_zero
        (p := qv.takeUntil u hu) (by omega)).symm
    · exact Or.inr (up_eq_of_not_mem ht hp h.symm qu hqu hv)
  · exact Or.inl (up_eq_of_not_mem ht hp h qv hqv hu)

/-- **A common ancestor**: the ends of a walk of length `d` are `a` and `b` steps below one node,
with `a + b ≤ d`. -/
theorem common_ancestor (ht : w.H.IsTree) (hp : PortsTowardRoot w r) {u v : Fin w.n}
    (q : w.H.Walk u v) :
    ∃ a b, a + b ≤ q.length ∧ (up w r)^[a] u = (up w r)^[b] v := by
  induction q with
  | nil => exact ⟨0, 0, le_rfl, rfl⟩
  | @cons u x v h q ih =>
    obtain ⟨a, b, hab, he⟩ := ih
    rw [SimpleGraph.Walk.length_cons]
    rcases up_adj ht hp h with hu | hx
    · exact ⟨a + 1, b, by omega, by rw [Function.iterate_succ_apply, hu, he]⟩
    · rcases a with _ | a
      · refine ⟨0, b + 1, by omega, ?_⟩
        rw [Function.iterate_succ_apply', ← he]
        exact hx.symm
      · refine ⟨a, b, by omega, ?_⟩
        rw [Function.iterate_succ_apply, hx] at he
        exact he

end tree

/-! ## 3. The climbing program and its runs -/

/-- An algorithm with an empty output channel. -/
def mute (p : GraphAgentProgram) : GraphAgentAlgorithm where
  program := p
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- **The climbing program** of a schedule `mv`: two agents whose register counts the rounds; an
agent at the root stays for ever, elsewhere it leaves through port `0` in the rounds its label
climbs. -/
def climber (mv : ℕ → ℕ → Bool) : GraphAgentProgram where
  agents := 2
  hagents := by decide
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, (0 : ℕ)⟩
  compute := fun D _ snap =>
    if snap.node = some 0 then (0, snap.own, .stay)
    else (0, { snap.own with reg := Nat.succ snap.own.reg },
      if h : 0 < D ∧ mv (snap.own.label.getD 0) snap.own.reg = true then .leave ⟨0, h.1⟩
      else .stay)

/-- The program reads only the root mark, so the root-only view does not change it. -/
theorem climber_rootOnly (mv : ℕ → ℕ → Bool) :
    (mute (climber mv)).rootOnly = mute (climber mv) := by
  have hk : (climber mv).rootOnly = climber mv := by
    have hn : ∀ x : Option ℕ, rootOnlyNode x = some 0 ↔ x = some 0 := by
      intro x
      by_cases hx : x = some 0 <;> simp [rootOnlyNode, hx]
    unfold GraphAgentProgram.rootOnly climber
    congr 1
    funext D s v
    simp only [hn]
  exact congrArg mute hk

/-- The configurations of the climbing program on an instance. -/
abbrev Conf (mv : ℕ → ℕ → Bool) (w : GraphAgentInstance) : Type :=
  Common.Configuration (graphAgentSystem w (climber mv)) (climber mv).stateType

section run

variable {mv : ℕ → ℕ → Bool} {w : GraphAgentInstance} {r : Fin w.n}

/-- The node field of the view is the internal label of the node. -/
theorem look_node (hvis : w.labelsVisible = true)
    (adv : (graphAgentSystem w (climber mv)).Adv) (c : Conf mv w)
    (i : Fin (climber mv).agents) :
    ((graphAgentSystem w (climber mv)).look adv (fun j => (c j).1) i).node =
      some (w.nodeLabel (c i).1.1) := by
  show (if w.labelsVisible = true then some (w.nodeLabel (c i).1.1) else none) = _
  rw [hvis]; rfl

/-- At the root nothing changes. -/
theorem step_root (hvis : w.labelsVisible = true) (hr : w.nodeLabel r = 0)
    (adv : (graphAgentSystem w (climber mv)).Adv) (c : Conf mv w)
    (i : Fin (climber mv).agents) (hi : (c i).1.1 = r) :
    (Common.step (graphAgentSystem w (climber mv)) ((climber mv).toAlgorithm w)
      Set.univ adv c i).1 = (c i).1 := by
  unfold Common.step
  simp only [Set.mem_univ, ite_true]
  have hc : (climber mv).compute w.D (c i).2
      ((graphAgentSystem w (climber mv)).look adv (fun j => (c j).1) i) =
      (⟨0, (climber mv).hstates⟩, ((graphAgentSystem w (climber mv)).look adv (fun j => (c j).1) i).own, .stay) :=
    ite_eq_left (by rw [look_node hvis, hi, hr])
  simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, hc]
  rfl

/-- Below the root the agent counts the round and climbs when its label says so. -/
theorem step_below (hvis : w.labelsVisible = true) (hr : w.nodeLabel r = 0)
    (hp : PortsTowardRoot w r)
    (adv : (graphAgentSystem w (climber mv)).Adv) (c : Conf mv w)
    (i : Fin (climber mv).agents) (hi : (c i).1.1 ≠ r) (l t : ℕ)
    (hl : (c i).1.2.label = some l) (hreg : (c i).1.2.reg = t) :
    (Common.step (graphAgentSystem w (climber mv)) ((climber mv).toAlgorithm w)
        Set.univ adv c i).1.1 = (if mv l t then up w r (c i).1.1 else (c i).1.1) ∧
      (Common.step (graphAgentSystem w (climber mv)) ((climber mv).toAlgorithm w)
        Set.univ adv c i).1.2.reg = t + 1 ∧
      (Common.step (graphAgentSystem w (climber mv)) ((climber mv).toAlgorithm w)
        Set.univ adv c i).1.2.label = some l := by
  obtain ⟨hD, hdeg, hup, -⟩ := up_spec hp _ hi
  unfold Common.step
  simp only [Set.mem_univ, ite_true]
  have hne : ¬ ((graphAgentSystem w (climber mv)).look adv (fun j => (c j).1) i).node = some 0 := by
    rw [look_node hvis]
    intro h
    exact hi (w.nodeLabel.injective ((Option.some.inj h).trans hr.symm))
  have hc : (climber mv).compute w.D (c i).2
      ((graphAgentSystem w (climber mv)).look adv (fun j => (c j).1) i) =
      (⟨0, (climber mv).hstates⟩, { (c i).1.2 with reg := Nat.succ (c i).1.2.reg },
        if h : 0 < w.D ∧ mv ((c i).1.2.label.getD 0) (c i).1.2.reg = true then .leave ⟨0, h.1⟩
        else .stay) := ite_eq_right hne
  simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, hc]
  refine ⟨?_, congrArg Nat.succ hreg, hl⟩
  rw [hl, hreg]
  cases hm : mv l t
  · simp [hm]; rfl
  · simp only [Option.getD_some, hm, hD, and_self, dite_true]
    rw [hup]
    exact ite_eq_left hdeg

variable (e : Common.RelaxedExecution (graphAgentSystem w (climber mv))
  ((climber mv).toAlgorithm w))

/-- **The run**: after `t` rounds an agent is `climbed mv l t` steps above its start, and its
register is `t` unless it is at the root. -/
theorem run_inv (hvis : w.labelsVisible = true) (hr : w.nodeLabel r = 0)
    (hp : PortsTowardRoot w r) (hfol : ∀ t i, e.FollowsStep t i) (hs : ∀ t, e.sched t = Set.univ)
    (i : Fin (climber mv).agents) (l : ℕ) (v : Fin w.n) (hv : (e.conf 0 i).1.1 = v)
    (hl : (e.conf 0 i).1.2.label = some l) (h0 : (e.conf 0 i).1.2.reg = (0 : ℕ)) (t : ℕ) :
    (e.conf t i).1.1 = (up w r)^[climbed mv l t] v ∧ (e.conf t i).1.2.label = some l ∧
      ((e.conf t i).1.1 = r ∨ (e.conf t i).1.2.reg = t) ∧
      ∀ K, (up w r)^[climbed mv l K] v = r → @LE.le ℕ _ (e.conf t i).1.2.reg K := by
  induction t with
  | zero => exact ⟨hv, hl, Or.inr h0, fun K _ => by rw [h0]; exact Nat.zero_le K⟩
  | succ t ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    have hst : e.conf (t + 1) i = Common.step (graphAgentSystem w (climber mv))
        ((climber mv).toAlgorithm w) Set.univ (e.adv t) (e.conf t) i := by
      rw [← hs t]; exact hfol t i
    have hsucc : climbed mv l (t + 1) = climbed mv l t + if mv l t then 1 else 0 := rfl
    by_cases hroot : (e.conf t i).1.1 = r
    · have h1 := step_root hvis hr (e.adv t) (e.conf t) i hroot
      rw [← hst] at h1
      rw [h1]
      refine ⟨?_, i2, Or.inl hroot, i4⟩
      rw [hroot, hsucc, Nat.add_comm, Function.iterate_add_apply, ← i1, hroot, up_iter_root]
    · have hreg := i3.resolve_left hroot
      obtain ⟨s1, s2, s3⟩ := step_below hvis hr hp (e.adv t) (e.conf t) i hroot l t i2 hreg
      rw [← hst] at s1 s2 s3
      refine ⟨?_, s3, Or.inr s2, fun K hK => ?_⟩
      · rw [s1, hsucc]
        cases mv l t
        · simpa using i1
        · show up w r (e.conf t i).1.1 = (up w r)^[climbed mv l t + 1] v
          rw [Function.iterate_succ_apply', ← i1]
      · rw [s2]
        by_contra hlt
        have hKt : climbed mv l K ≤ climbed mv l t := climbed_mono mv l (by omega)
        apply hroot
        rw [i1, ← Nat.sub_add_cancel hKt, Function.iterate_add_apply, hK, up_iter_root]

end run

/-! ## 4. The claims over the oriented model -/

/-- The parts of the oriented model: the variant's parts with visible node labels. -/
noncomputable abbrev orientedParts : Parts :=
  { parts_labelled_infinite_trees_simultaneous with
    nodeIds := Assumptions.Model.NodeIds.Labelled.meaning }

/-- The climbing algorithm in the oriented model. -/
noncomputable def climberAlgo (mv : ℕ → ℕ → Bool) :
    model_labelled_infinite_trees_simultaneous_oriented.Algo :=
  ⟨mute (climber mv), fun _ _ _ _ => rfl⟩

/-- The two agents of the program. -/
def agentA (mv : ℕ → ℕ → Bool) : Fin (climber mv).agents := ⟨0, by show 0 < 2; omega⟩
/-- The second agent of the program. -/
def agentB (mv : ℕ → ℕ → Bool) : Fin (climber mv).agents := ⟨1, by show 1 < 2; omega⟩

/-- **The schedule condition on an instance**: distinct positive labels `≤ L` realise every pair
`a + b ≤ d` within `T` rounds. -/
def MeetsBy (mv : ℕ → ℕ → Bool) (w : GraphAgentInstance) (T : ℕ) : Prop :=
  ∀ l₁ l₂, l₁ ≠ l₂ → l₁ ≤ GraphAgentsArbitraryLabels.labelSpace w →
    l₂ ≤ GraphAgentsArbitraryLabels.labelSpace w →
    ∀ a b, a + b ≤ GraphAgentsArbitraryLabels.startDistance w →
      ∃ t ≤ T, ∃ s, climbed mv l₁ t = a + s ∧ climbed mv l₂ t = b + s

/-- **One admitted instance**: the climbing algorithm solves it, with the time of the schedule. -/
theorem climber_instance (mv : ℕ → ℕ → Bool) (hunb : ∀ l n, ∃ t, n ≤ climbed mv l t)
    (w : GraphAgentInstance)
    (hw : model_labelled_infinite_trees_simultaneous_oriented.admits (climberAlgo mv) w) (T : ℕ)
    (hT : MeetsBy mv w T) :
    model_labelled_infinite_trees_simultaneous_oriented.Solves (climberAlgo mv) w ∧
      model_labelled_infinite_trees_simultaneous_oriented.timeBounded (climberAlgo mv) w ∧
      model_labelled_infinite_trees_simultaneous_oriented.time (climberAlgo mv) w ≤ T := by
  obtain ⟨hteam, ⟨-, hids, -, hgood, -, htree, hconn, -, -, -, hvis, -⟩, r, hr, hp⟩ := hw
  have hteam2 : w.team = 2 := hteam
  have hinj : Function.Injective w.labels := hids
  have htree' : w.H.IsTree := htree
  have hvis' : w.labelsVisible = true := hvis
  have hgc : w.goodCount = 2 := by rw [hgood.2.2 rfl, hteam2]
  have hag : (climber mv).agents = w.team := hteam.symm
  -- every run
  have hrun : ∀ (h : (climber mv).agents = w.team)
      (e : Common.RelaxedExecution (graphAgentSystem w (climber mv)) ((climber mv).toAlgorithm w)),
      IsFSync e.sched → e.conf 0 = orientedParts.initialConf w (climber mv) h →
      orientedParts.execOk axes_labelled_infinite_trees_simultaneous w h e →
      ∀ t i, (e.conf t i).1.1 =
          (up w r)^[climbed mv (w.labels (Fin.cast h i)) t] (w.start (Fin.cast h i)) ∧
        ∀ K, (up w r)^[climbed mv (w.labels (Fin.cast h i)) K] (w.start (Fin.cast h i)) = r →
          @LE.le ℕ _ (e.conf t i).1.2.reg K := by
    intro h e hs h0 hok t i
    have hfol : ∀ t i, e.FollowsStep t i := hok.1
    have := run_inv e hvis' hr hp hfol hs i (w.labels (Fin.cast h i)) (w.start (Fin.cast h i))
      (by rw [h0]; rfl) (by rw [h0]; rfl) (by rw [h0]; rfl) t
    exact ⟨this.1, this.2.2.2⟩
  -- the meeting round
  have hne : agentA mv ≠ agentB mv := fun h => absurd (congrArg Fin.val h)
    (by show ¬ ((0 : ℕ) = 1); decide)
  obtain ⟨t, htT, hmeet⟩ : ∃ t ≤ T,
      (up w r)^[climbed mv (w.labels (Fin.cast hag (agentA mv))) t]
        (w.start (Fin.cast hag (agentA mv))) =
      (up w r)^[climbed mv (w.labels (Fin.cast hag (agentB mv))) t]
        (w.start (Fin.cast hag (agentB mv))) := by
    obtain ⟨q, hq⟩ := (htree'.1).exists_walk_length_eq_dist (w.start (Fin.cast hag (agentA mv)))
      (w.start (Fin.cast hag (agentB mv)))
    obtain ⟨a, b, hab, he⟩ := common_ancestor htree' hp q
    have hd : w.H.dist (w.start (Fin.cast hag (agentA mv))) (w.start (Fin.cast hag (agentB mv))) ≤
        GraphAgentsArbitraryLabels.startDistance w :=
      Finset.le_sup (f := fun ij : Fin w.team × Fin w.team =>
        w.H.dist (w.start ij.1) (w.start ij.2))
        (Finset.mem_univ (Fin.cast hag (agentA mv), Fin.cast hag (agentB mv)))
    obtain ⟨t, ht, s, h1, h2⟩ := hT _ _
      (fun h => hne (Fin.cast_injective _ (hinj h)))
      (GraphAgentsArbitraryLabels.label_le_space w _)
      (GraphAgentsArbitraryLabels.label_le_space w _) a b (by omega)
    refine ⟨t, ht, ?_⟩
    rw [h1, h2, Nat.add_comm a, Nat.add_comm b, Function.iterate_add_apply,
      Function.iterate_add_apply, he]
  have hTB : orientedParts.TimeBound axes_labelled_infinite_trees_simultaneous (mute (climber mv))
      w hag T := by
    intro e hs h0 hok
    refine ⟨t, by omega, agentA mv, agentB mv, ?_, ?_, hne, ?_⟩
    · simp only [goodTeamOf]; rw [hgc]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (agentA mv).isLt⟩
    · simp only [goodTeamOf]; rw [hgc]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (agentB mv).isLt⟩
    · exact ((hrun hag e hs h0 hok t _).1.trans hmeet).trans (hrun hag e hs h0 hok t _).1.symm
  refine ⟨?_, ?_, ?_⟩
  · show orientedParts.graphTask axes_labelled_infinite_trees_simultaneous
      (mute (climber mv)).rootOnly w (fun e => orientedParts.read _ w e)
    rw [climber_rootOnly]
    refine ⟨hag, ⟨fun _ _ _ _ => rfl, ?_⟩,
      fun h => absurd (h : GraphAgentFamily.rendezvous = .exploration) (by decide),
      fun _ => hteam2, ?_⟩
    · have hK : ∀ i : Fin w.team, ∃ K, (up w r)^[climbed mv (w.labels i) K] (w.start i) = r := by
        intro i
        obtain ⟨n, hn⟩ := up_reaches htree' hp (w.start i)
        obtain ⟨K, hK⟩ := hunb (w.labels i) n
        refine ⟨K, ?_⟩
        rw [← Nat.sub_add_cancel hK, Function.iterate_add_apply, hn, up_iter_root]
      choose K hK using hK
      refine ⟨Nat.size (Finset.univ.sup K), ?_⟩
      rintro _ ⟨x, ⟨h, e, t, i, hs, h0, hok, -, -, rfl⟩, rfl⟩
      show Nat.size (e.conf t i).1.2.reg ≤ _
      exact Nat.size_le_size (((hrun h e hs h0 hok t i).2 _ (hK _)).trans
        (Finset.le_sup (f := K) (Finset.mem_univ _)))
    · intro h e hs h0 hok
      exact ⟨t, agentA mv, agentB mv, hne,
        ((hrun hag e hs h0 hok t _).1.trans hmeet).trans (hrun hag e hs h0 hok t _).1.symm⟩
  · show ∃ h : (mute (climber mv)).rootOnly.program.agents = w.team, ∃ t,
      orientedParts.TimeBound axes_labelled_infinite_trees_simultaneous
        (mute (climber mv)).rootOnly w h t
    rw [climber_rootOnly]
    exact ⟨hag, T, hTB⟩
  · show leastTime (orientedParts.TimeBound axes_labelled_infinite_trees_simultaneous
      (mute (climber mv)).rootOnly w) ≤ T
    rw [climber_rootOnly]
    classical
    unfold leastTime
    rw [dite_eq_left (show (mute (climber mv)).program.agents = w.team from hag), dite_eq_left ⟨T, hTB⟩]
    exact Nat.find_min' _ hTB

/-- **The claim of a schedule** on a class of instances with a member. -/
theorem claim_of_schedule (mv : ℕ → ℕ → Bool) (hunb : ∀ l n, ∃ t, n ≤ climbed mv l t)
    (P : GraphAgentInstance → Prop) (rate : GraphAgentInstance → ℕ)
    (hne : ∃ (alg : model_labelled_infinite_trees_simultaneous_oriented.Algo)
      (w : GraphAgentInstance), model_labelled_infinite_trees_simultaneous_oriented.admits alg w ∧
        w.team = 2 ∧ P w)
    (hT : ∀ w, P w → MeetsBy mv w (rate w)) :
    ClaimTOn model_labelled_infinite_trees_simultaneous_oriented P (.exact 2) .finite .finite
      (.atMost rate) := by
  refine ⟨climberAlgo mv, 0, ?_, trivial, trivial, ⟨fun w hw => ?_, fun w hw => ?_⟩,
    fun w hw => ?_⟩
  · obtain ⟨alg, w, ⟨-, hin⟩, ht, hP⟩ := hne
    exact ⟨w, ⟨⟨ht, hin⟩, ht⟩, hP⟩
  · exact (climber_instance mv hunb w hw.1.1 _ (hT w hw.2)).2.2
  · exact (climber_instance mv hunb w hw.1.1 _ (hT w hw.2)).2.1
  · exact (climber_instance mv hunb w hw.1.1 _ (hT w hw.2)).1

/-- A label at most `L` has at most `log₂ L + 1` bits. -/
theorem lt_pow_of_le {l L n : ℕ} (h : l ≤ L) (hn : Nat.log2 L + 1 ≤ n) : l < 2 ^ n :=
  lt_of_le_of_lt h (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by norm_num) hn))

/-- The least power of two above a positive number, and its double bound. -/
theorem pow_log2_bounds {x : ℕ} (hx : 1 ≤ x) :
    x ≤ 2 ^ (Nat.log2 x + 1) ∧ 2 ^ (Nat.log2 x + 1) ≤ 2 * x := by
  refine ⟨Nat.lt_log2_self.le, ?_⟩
  have := Nat.log2_self_le (n := x) (by omega)
  rw [pow_succ]
  omega

/-- At distance zero the agents meet at once. -/
theorem meetsBy_zero (mv : ℕ → ℕ → Bool) (w : GraphAgentInstance) (T : ℕ)
    (h : GraphAgentsArbitraryLabels.startDistance w = 0) : MeetsBy mv w T := by
  intro l₁ l₂ _ _ _ a b hab
  exact ⟨0, Nat.zero_le _, 0, by show 0 = a + 0; omega, by show 0 = b + 0; omega⟩

/-- **[Bhagat2024Deterministic] Theorem 3.1** (a known bound `B` on the labels): time
`O(d log B)`. -/
theorem known_label_bound :
    KnownBoundTimeOn model_labelled_infinite_trees_simultaneous_oriented
      (fun B w => model_labelled_infinite_trees_simultaneous_oriented.labelSpace w ≤ B)
      (fun B w => model_labelled_infinite_trees_simultaneous_oriented.startDistance w *
        (Nat.log2 B + 1)) := by
  refine ⟨64, fun B hne => ?_⟩
  have hN : ∀ i : ℕ, 0 < (fun _ : ℕ => Nat.log2 B + 1) i := fun _ => Nat.succ_pos _
  have hR : ∀ i : ℕ, 0 < (fun i : ℕ => 2 ^ i) i := fun _ => by positivity
  refine claim_of_schedule (climbs (fun _ => Nat.log2 B + 1) (fun i => 2 ^ i))
    (climbed_unbounded hN hR) _ _ hne fun w hw => ?_
  change GraphAgentsArbitraryLabels.labelSpace w ≤ B at hw
  show MeetsBy _ w (64 * (GraphAgentsArbitraryLabels.startDistance w * (Nat.log2 B + 1)))
  rcases Nat.eq_zero_or_pos (GraphAgentsArbitraryLabels.startDistance w) with h0 | hd
  · exact meetsBy_zero _ w _ h0
  intro l₁ l₂ hl h1 h2 a b hab
  generalize GraphAgentsArbitraryLabels.startDistance w = d at *
  obtain ⟨p1, p2⟩ := pow_log2_bounds hd
  obtain ⟨t, ht, h⟩ := schedule_meet hN hR
    (fun i => by
      simp only [stageLen, pow_succ]
      constructor <;> nlinarith [Nat.zero_le ((Nat.log2 B + 1) * 2 ^ i)])
    l₁ l₂ (Nat.log2 d + 1) a b d hl (lt_pow_of_le (h1.trans hw) le_rfl)
    (lt_pow_of_le (h2.trans hw) le_rfl) p1 (p1.trans (Nat.pow_le_pow_right (by norm_num)
      (Nat.le_succ _))) (by omega) (by omega)
  refine ⟨t, ht.trans ?_, h⟩
  have := Nat.mul_le_mul_left (Nat.log2 B + 1) p2
  simp only [stageLen]
  nlinarith

/-- **[Bhagat2024Deterministic] Theorem 3.2** (a known bound `B` on the distance): time
`O(B log L)`. -/
theorem known_distance_bound :
    KnownBoundTimeOn model_labelled_infinite_trees_simultaneous_oriented
      (fun B w => model_labelled_infinite_trees_simultaneous_oriented.startDistance w ≤ B)
      (fun B w => B *
        (Nat.log2 (model_labelled_infinite_trees_simultaneous_oriented.labelSpace w) + 1)) := by
  refine ⟨64, fun B hne => ?_⟩
  have hN : ∀ i : ℕ, 0 < (fun i : ℕ => 2 ^ i) i := fun _ => by positivity
  have hR : ∀ i : ℕ, 0 < (fun _ : ℕ => max B 1) i := fun _ => by simp
  refine claim_of_schedule (climbs (fun i => 2 ^ i) (fun _ => max B 1))
    (climbed_unbounded hN hR) _ _ hne fun w hw => ?_
  change GraphAgentsArbitraryLabels.startDistance w ≤ B at hw
  show MeetsBy _ w (64 * (B * (Nat.log2 (GraphAgentsArbitraryLabels.labelSpace w) + 1)))
  rcases Nat.eq_zero_or_pos B with h0 | hB
  · exact meetsBy_zero _ w _ (by omega)
  rw [max_eq_left hB] at hR ⊢
  intro l₁ l₂ hl h1 h2 a b hab
  generalize GraphAgentsArbitraryLabels.labelSpace w = L at *
  obtain ⟨p1, p2⟩ := pow_log2_bounds (Nat.succ_pos (Nat.log2 L))
  generalize hi : Nat.log2 (Nat.log2 L).succ + 1 = i at *
  have p3 : 2 ^ i ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
  obtain ⟨t, ht, h⟩ := schedule_meet hN hR
    (fun i => by
      simp only [stageLen, pow_succ]
      constructor <;> nlinarith [Nat.zero_le (2 ^ i * B)])
    l₁ l₂ i a b B hl (lt_pow_of_le h1 (p1.trans p3))
    (lt_pow_of_le h2 (p1.trans p3)) le_rfl le_rfl (by omega) (by omega)
  refine ⟨t, ht.trans ?_, h⟩
  have := Nat.mul_le_mul_left B p2
  simp only [stageLen]
  nlinarith

/-- **[Bhagat2024Deterministic] Theorems 3.1 and 3.2, the generated row.** -/
theorem obligation_Bhagat2024Deterministic_labelled_infinite_trees_simultaneous_0 :
    Claims.rendezvous.obligation_Bhagat2024Deterministic_labelled_infinite_trees_simultaneous_0_at_model :=
  ⟨known_label_bound, known_distance_bound⟩

/-- The witness of the oriented model: the two-node path with a visible mark at node `0`. -/
theorem oriented_inhabited :
    ∃ (alg : model_labelled_infinite_trees_simultaneous_oriented.Algo) (w : GraphAgentInstance),
      model_labelled_infinite_trees_simultaneous_oriented.admits alg w ∧ w.team = 2 ∧ True := by
  have hinj : Function.Injective (fun i : Fin 2 => i.val + 1) := fun i j h =>
    Fin.ext (Nat.succ_injective h)
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, -, o12⟩ :=
    pathOf_ok .simultaneous 0 2 (by norm_num) id (fun i => i.val + 1) hinj fun i => Nat.succ_pos _
  refine ⟨climberAlgo fun _ _ => false,
    { pathOf 0 2 (by norm_num) id (fun i => i.val + 1) with labelsVisible := true },
    ⟨rfl, ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, rfl, LabelSpaceOk.of_zero _ _ rfl⟩,
      (0 : Fin 2), rfl, ?_⟩, rfl, trivial⟩
  intro v hv
  change Fin 2 at v
  obtain rfl : v = 1 := by
    fin_cases v
    · exact (hv rfl).elim
    · rfl
  refine ⟨(0 : Fin 2), rfl, (by decide : 0 < pdeg 0 1), ?_⟩
  have h : (SimpleGraph.pathGraph 2).Adj 1 0 := by rw [SimpleGraph.pathGraph_adj]; right; rfl
  have hP : (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil).IsPath := by
    simp [SimpleGraph.Walk.isPath_def]
  exact ⟨h, SimpleGraph.Walk.nil, hP⟩

/-- **[Bhagat2024Deterministic] Theorem 3.3, the generated row**: without any advice the agents
meet in time `O(d² + log² L)`. -/
theorem obligation_Bhagat2024Deterministic_labelled_infinite_trees_simultaneous_1 :
    Claims.rendezvous.obligation_Bhagat2024Deterministic_labelled_infinite_trees_simultaneous_1_at_model := by
  have hN : ∀ i : ℕ, 0 < (fun i : ℕ => 2 ^ i) i := fun _ => by positivity
  have key : ClaimTOn model_labelled_infinite_trees_simultaneous_oriented (fun _ => True)
      (.exact 2) .finite .finite (.atMost fun w =>
        256 * ((GraphAgentsArbitraryLabels.startDistance w) ^ 2 +
          (Nat.log2 (GraphAgentsArbitraryLabels.labelSpace w) + 1) ^ 2)) := by
    refine claim_of_schedule (climbs (fun i => 2 ^ i) (fun i => 2 ^ i))
      (climbed_unbounded hN hN) _ _ oriented_inhabited fun w _ => ?_
    intro l₁ l₂ hl h1 h2 a b hab
    generalize GraphAgentsArbitraryLabels.startDistance w = d at *
    generalize GraphAgentsArbitraryLabels.labelSpace w = L at *
    obtain ⟨x, hx⟩ : ∃ x, x = d + (Nat.log2 L + 1) := ⟨_, rfl⟩
    obtain ⟨p1, p2⟩ := pow_log2_bounds (show 1 ≤ x by omega)
    generalize Nat.log2 x + 1 = i at *
    have p3 : 2 ^ i ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
    obtain ⟨t, ht, h⟩ := schedule_meet hN hN
      (fun i => by
        simp only [stageLen, pow_succ]
        constructor <;> nlinarith [Nat.zero_le (2 ^ i * 2 ^ i)])
      l₁ l₂ i a b d hl (lt_pow_of_le h1 (by omega))
      (lt_pow_of_le h2 (by omega)) (by omega) (by omega)
      (by omega) (by omega)
    refine ⟨t, ht.trans ?_, h⟩
    have h4 : 2 ^ i * 2 ^ i ≤ 2 * x * (2 * x) := Nat.mul_le_mul p2 p2
    have h5 : x * x ≤ 2 * (d ^ 2 + (Nat.log2 L + 1) ^ 2) := by
      rw [hx]
      zify
      nlinarith [sq_nonneg ((d : ℤ) - ((Nat.log2 L : ℤ) + 1))]
    simp only [stageLen]
    nlinarith
  obtain ⟨alg, C, ⟨w0, hw0⟩, hc, hb, ⟨ht1, ht2⟩, hs⟩ := key
  exact ⟨alg, C, ⟨w0, hw0.1⟩, trivial, trivial,
    ⟨⟨256, fun w hw => (ht1 w ⟨hw, trivial⟩).trans (Nat.le_add_right _ _)⟩,
      fun w hw => ht2 w ⟨hw, trivial⟩⟩, fun w hw => hs w ⟨hw, trivial⟩⟩

/-- **The hard instance**: for every two-agent algorithm there are labels of `[4^N, 2·4^N)` with
which the agents of the long path do not meet in the first `N h` rounds.  The instance and the run
are `PathLabelLower.hard_instance`; this reads the time of the model on that run. -/
theorem hard_instance (A : model_labelled_infinite_trees_simultaneous.Algo)
    (hA : A.1.program.agents = 2) (N h d : ℕ) (hN : 1 ≤ N) (hh : 0 < h)
    (hd : 3 * h ≤ d ∨ (h = 1 ∧ 1 ≤ d)) :
    ∃ w : GraphAgentInstance, model_labelled_infinite_trees_simultaneous.admits A w ∧
      InternalRegular w ∧ GraphAgentsArbitraryLabels.startDistance w = d ∧
      d ≤ startBall w ∧ startBall w ≤ 2 * d + 1 ∧
      Nat.log2 (GraphAgentsArbitraryLabels.labelSpace w) = 2 * N ∧
      (¬ model_labelled_infinite_trees_simultaneous.timeBounded A w ∨
        N * h + 1 ≤ model_labelled_infinite_trees_simultaneous.time A w) := by
  obtain ⟨w, hok, hreg, hdist, hb1, hb2, hlog, hag, e, hsched, h0, hex, hapart⟩ :=
    PathLabelLower.hard_instance .simultaneous A.1.program hA N h d hN hh hd
  refine ⟨w, ⟨hag.symm, hok⟩, hreg, hdist, hb1, hb2, hlog, ?_⟩
  by_cases hb : model_labelled_infinite_trees_simultaneous.timeBounded A w
  · right
    obtain ⟨hag', hex'⟩ : ∃ hag : A.1.program.agents = w.team,
        ∃ t, parts_labelled_infinite_trees_simultaneous.TimeBound
          axes_labelled_infinite_trees_simultaneous A.1 w hag t := hb
    show N * h + 1 ≤ leastTime (parts_labelled_infinite_trees_simultaneous.TimeBound
      axes_labelled_infinite_trees_simultaneous A.1 w)
    have hleast : parts_labelled_infinite_trees_simultaneous.TimeBound
        axes_labelled_infinite_trees_simultaneous A.1 w hag'
        (leastTime (parts_labelled_infinite_trees_simultaneous.TimeBound
          axes_labelled_infinite_trees_simultaneous A.1 w)) := by
      classical
      unfold leastTime
      rw [dite_eq_left hag', dite_eq_left hex']
      exact Nat.find_spec hex'
    have hfs : IsFSync e.sched := fun t => hsched t
    obtain ⟨t, ht, i, j, -, -, hij, hpos⟩ := hleast e hfs h0 hex
    rw [execDelay_of_FSync e hfs, zero_add] at ht
    by_contra hlt
    exact hapart t (by omega) i j hij hpos
  · exact Or.inl hb

/-- A solver of a class that contains the paths with co-located starts has two agents. -/
theorem two_agents (A : model_labelled_infinite_trees_simultaneous.Algo)
    (P : GraphAgentInstance → Prop)
    (hP : ∀ k hk, P (pathOf 0 k hk (fun _ => 0) (fun i => i.val + 1)))
    (hsol : ∀ w, model_labelled_infinite_trees_simultaneous.admits A w → P w →
      model_labelled_infinite_trees_simultaneous.Solves A w) : A.1.program.agents = 2 := by
  have hS := hsol (pathOf 0 A.1.program.agents A.1.program.hagents (fun _ => 0)
    (fun i => i.val + 1))
    ⟨rfl, pathOf_ok .simultaneous _ _ _ _ _ (fun i j h => Fin.ext (Nat.succ_injective h))
      fun i => Nat.succ_pos _⟩ (hP _ _)
  exact hS.2.2.2.1 rfl

/-- **[Bhagat2024Deterministic] Theorem 2.2 and Corollary 2.3, the generated row**: `Ω(z(d))`,
`Ω(d log L)`, and `Ω(log L)` at distance at most one, on internally regular trees. -/
theorem obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_simultaneous_0 :
    Claims.rendezvous.obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_simultaneous_0_at_model := by
  refine ⟨?_, ?_, ?_⟩
  · intro A hsol
    have hA := two_agents A InternalRegular (fun _ _ => pathOf_regular _ _ _ _ _) hsol
    refine ⟨9, by norm_num, fun N0 => ?_⟩
    obtain ⟨w, hadm, hreg, -, hb1, hb2, -, ht⟩ :=
      hard_instance A hA (N0 + 1) (N0 + 1) (4 * (N0 + 1)) (by omega) (by omega) (by omega)
    refine ⟨w, hadm, hreg, (show N0 ≤ startBall w by omega), ht.imp id fun ht => ?_⟩
    show startBall w ≤ 9 * model_labelled_infinite_trees_simultaneous.time A w + 9
    nlinarith
  · intro A hsol
    have hA := two_agents A InternalRegular (fun _ _ => pathOf_regular _ _ _ _ _) hsol
    refine ⟨12, by norm_num, fun N0 => ?_⟩
    obtain ⟨w, hadm, hreg, hdist, -, -, hlog, ht⟩ :=
      hard_instance A hA (N0 + 1) (N0 + 1) (4 * (N0 + 1)) (by omega) (by omega) (by omega)
    have hf : GraphAgentsArbitraryLabels.startDistance w *
        (Nat.log2 (GraphAgentsArbitraryLabels.labelSpace w) + 1) =
        4 * (N0 + 1) * (2 * (N0 + 1) + 1) := by rw [hdist, hlog]
    refine ⟨w, hadm, hreg, ?_, ht.imp id fun ht => ?_⟩
    · show N0 ≤ GraphAgentsArbitraryLabels.startDistance w *
        (Nat.log2 (GraphAgentsArbitraryLabels.labelSpace w) + 1)
      rw [hf]; nlinarith
    · show GraphAgentsArbitraryLabels.startDistance w *
        (Nat.log2 (GraphAgentsArbitraryLabels.labelSpace w) + 1) ≤
          12 * model_labelled_infinite_trees_simultaneous.time A w + 12
      rw [hf]; nlinarith
  · intro A hsol
    have hA := two_agents A (fun w => InternalRegular w ∧
        GraphAgentsArbitraryLabels.startDistance w ≤ 1)
      (fun k hk => ⟨pathOf_regular _ _ _ _ _, Finset.sup_le fun ij _ => by
        show (SimpleGraph.pathGraph (0 + 2)).dist (0 : Fin (0 + 2)) 0 ≤ 1
        simp⟩) hsol
    refine ⟨2, by norm_num, fun N0 => ?_⟩
    obtain ⟨w, hadm, hreg, hdist, -, -, hlog, ht⟩ :=
      hard_instance A hA (N0 + 1) 1 1 (by omega) (by omega) (Or.inr ⟨rfl, le_rfl⟩)
    refine ⟨w, hadm, ⟨hreg, hdist.le⟩, ?_, ht.imp id fun ht => ?_⟩
    · show N0 ≤ Nat.log2 (GraphAgentsArbitraryLabels.labelSpace w) + 1
      rw [hlog]; omega
    · show Nat.log2 (GraphAgentsArbitraryLabels.labelSpace w) + 1 ≤
        2 * model_labelled_infinite_trees_simultaneous.time A w + 2
      rw [hlog]; omega

/-- The class of the lower bound has an admitted member. -/
theorem obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_simultaneous_0_at_model_inhabited :
    Claims.rendezvous.obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_simultaneous_0_at_model_inhabited :=
  ⟨⟨mute (climber fun _ _ => false), fun _ _ _ _ => rfl⟩,
    pathOf 0 2 (by norm_num) (fun _ => 0) (fun i => i.val + 1),
    ⟨rfl, pathOf_ok .simultaneous _ _ _ _ _ (fun i j h => Fin.ext (Nat.succ_injective h))
      fun i => Nat.succ_pos _⟩, pathOf_regular _ _ _ _ _⟩

end MobilityMatters.Survey.Rendezvous.RowsLabelledInfiniteTreesSimultaneous
