module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers11

@[expose] public section

/-!
# Two adjacent occupied nodes, k >= 3, every ring

[Navarra2025Oblivious] Theorem III.2 i) (p.3): if the robots stand on two adjacent nodes of a ring
and there are `k ≥ 3` of them, no rule gathers them under round robin.  Stated for every axes with
no multiplicity detection and a sequential round-robin scheduler, so that it serves `ring-rr` and
`ring-rr-distinct` alike: for the given program and start, the adversary has an execution (a
round-robin order and orientations) that never gathers.

Status: PROVED (`twoAdjacent_never`), for every ring size `n ≥ 3`, every team `k ≥ 3` and every
start on two adjacent nodes `x, x + 1` that is not gathered.

The adversary orients every robot so that the other occupied neighbour is `+1` in its frame
(`ta_orient`); then every robot of a two-adjacent-nodes configuration sees the view
`[1, 1, 0, …, 0]` (`ta_view_canon`), and the rule is its one answer `m` there:

* `stay`: nothing moves (`ta_stay_pos`);
* `fwd` (toward the other node): each activation flips the robot to the other node.  The order
  starts with `a, b, d` where `a, d` are on one node and `b` on the other
  (`ta_perm_three`); robot `j`
  stands on the node of parity `bit j + (its activations)` (`ta_posF`, `ta_fwd_pos`), and in every
  round two consecutive robots of the order with equally many activations stand on different nodes
  (`ta_posF_split`);
* `bwd` (away): a single move never gathers: the only gathering move is a lone robot stepping
  toward the tower of all others, and at that view the rule steps away (`ta_bwd_step`).

This generalises `RingRR.pos_never` (the ring of four nodes, start `j ↦ j mod 2`).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- In a ring of size `n ≥ 3`, `1` is not `0` in `ZMod n`: `n` does not divide `1`. -/
theorem ta_one_ne {n : ℕ} (hn : 3 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h
  have h' : ((1 : ℕ) : ZMod n) = 0 := by rw [Nat.cast_one]; exact h
  have := Nat.le_of_dvd (by norm_num) ((CharP.cast_eq_zero_iff (ZMod n) n 1).mp h')
  omega

/-! ## 1. The canonical view and the adversary's orientation -/

/-- The canonical view: the robot's node and the next one occupied. -/
def ta_Vc (n : ℕ) : ZMod n → ℕ := fun z => if z = 0 ∨ z = 1 then 1 else 0

/-- **The canonical view**: if the occupied nodes are `p` and `p + s`, the robot on `p` with the
orientation `s` sees `[1, 1, 0, …, 0]`. -/
theorem ta_view_canon {n k : ℕ} (c : Fin k → ZMod n) (p : ZMod n) (o : Bool)
    (hocc : ∀ l, c l = p ∨ c l = p + sign o) (h0 : ∃ l, c l = p) (h1 : ∃ l, c l = p + sign o) :
    view .none c p o = ta_Vc n := by
  have hs := sign_mul_self (n := n) o
  have key : ∀ z : ZMod n,
      (p + sign o * z = p ↔ z = 0) ∧ (p + sign o * z = p + sign o ↔ z = 1) := by
    intro z
    refine ⟨⟨fun h => ?_, fun h => by rw [h]; ring⟩, ⟨fun h => ?_, fun h => by rw [h]; ring⟩⟩
    · have h' : sign o * z = 0 := by linear_combination h
      have e : z = sign o * (sign o * z) := by linear_combination (-z) * hs
      rw [e, h', mul_zero]
    · have h' : sign o * (z - 1) = 0 := by linear_combination h
      have e : z - 1 = sign o * (sign o * (z - 1)) := by linear_combination (-(z - 1)) * hs
      rw [h', mul_zero] at e
      exact sub_eq_zero.mp e
  funext z
  simp only [view, ta_Vc, cap_none_eq, count_eq_zero_iff]
  by_cases hz : z = 0 ∨ z = 1
  · rw [ite_eq_left hz, ite_eq_right]
    rcases hz with hz | hz
    · obtain ⟨l, hl⟩ := h0; exact fun h => h l (hl.trans ((key z).1.mpr hz).symm)
    · obtain ⟨l, hl⟩ := h1; exact fun h => h l (hl.trans ((key z).2.mpr hz).symm)
  · rw [ite_eq_right hz, ite_eq_left]
    intro l hl
    rcases hocc l with h | h
    · exact hz (Or.inl ((key z).1.mp (hl.symm.trans h)))
    · exact hz (Or.inr ((key z).2.mp (hl.symm.trans h)))

/-- The adversary's orientation: `+1` when the next node is occupied. -/
def ta_orient {n k : ℕ} (c : Fin k → ZMod n) (j : Fin k) : Bool :=
  decide (∃ l, c l = c j + 1)

/-- On two adjacent occupied nodes the orientation points to the other one. -/
theorem ta_orient_pair {n k : ℕ} (h1 : (1 : ZMod n) ≠ 0) (h2 : (2 : ZMod n) ≠ 0)
    (c : Fin k → ZMod n) (j : Fin k) (y : ZMod n)
    (hocc : ∀ l, c l = c j ∨ c l = y) (hy : ∃ l, c l = y) (hadj : y = c j + 1 ∨ y = c j - 1) :
    y = c j + sign (ta_orient c j) := by
  unfold ta_orient
  rcases hadj with h | h
  · have hex : ∃ l, c l = c j + 1 := by obtain ⟨l, hl⟩ := hy; exact ⟨l, hl.trans h⟩
    rw [decide_eq_true hex, h]; simp [sign]
  · have hn : ¬ ∃ l, c l = c j + 1 := by
      rintro ⟨l, hl⟩
      rcases hocc l with h' | h'
      · exact h1 (by linear_combination hl.symm.trans h')
      · exact h2 (by linear_combination hl.symm.trans (h'.trans h))
    rw [decide_eq_false hn, h]; simp [sign, sub_eq_add_neg]

/-! ## 2. Two adjacent occupied nodes `x, x + 1` -/

/-- Every robot on `x` or `x + 1`, and both occupied. -/
def ta_PairOK {n k : ℕ} (x : ZMod n) (c : Fin k → ZMod n) : Prop :=
  (∀ l, c l = x ∨ c l = x + 1) ∧ (∃ l, c l = x) ∧ (∃ l, c l = x + 1)

/-- The other node of the pair. -/
def ta_oth {n : ℕ} (x p : ZMod n) : ZMod n := if p = x then x + 1 else x

/-- If every robot stands on `x` or `x + 1` and two robots `i` and `j` stand on different nodes, then both nodes are occupied, so the configuration satisfies `ta_PairOK x c`. -/
theorem ta_pairOK_of {n k : ℕ} {x : ZMod n} {c : Fin k → ZMod n}
    (hall : ∀ l, c l = x ∨ c l = x + 1) (i j : Fin k) (hij : c i ≠ c j) : ta_PairOK x c := by
  refine ⟨hall, ?_, ?_⟩
  · rcases hall i with h | h
    · exact ⟨i, h⟩
    · rcases hall j with h' | h'
      · exact ⟨j, h'⟩
      · exact absurd (h.trans h'.symm) hij
  · rcases hall i with h | h
    · rcases hall j with h' | h'
      · exact absurd (h.trans h'.symm) hij
      · exact ⟨j, h'⟩
    · exact ⟨i, h⟩

/-- A configuration with `ta_PairOK x c` occupies both `x` and `x + 1`; since `x ≠ x + 1`, it is not gathered. -/
theorem ta_pair_not_gathered {n k : ℕ} {x : ZMod n} (hx : x ≠ x + 1) {c : Fin k → ZMod n}
    (hc : ta_PairOK x c) : ¬ Gathered c := by
  rintro hg
  obtain ⟨-, ⟨l, hl⟩, ⟨l', hl'⟩⟩ := hc
  exact hx (hl.symm.trans ((hg l l').trans hl'))

/-- For a robot `j` in a `ta_PairOK x c` configuration, the adversary orientation `ta_orient c j` points from `c j` to the other node `ta_oth x (c j)`, and `j` sees the canonical view `ta_Vc n`. -/
theorem ta_pair_view {n k : ℕ} (h1 : (1 : ZMod n) ≠ 0) (h2 : (2 : ZMod n) ≠ 0) {x : ZMod n}
    (c : Fin k → ZMod n) (hc : ta_PairOK x c) (j : Fin k) :
    c j + sign (ta_orient c j) = ta_oth x (c j) ∧ view .none c (c j) (ta_orient c j) = ta_Vc n := by
  obtain ⟨hall, ⟨l0, hl0⟩, ⟨l1, hl1⟩⟩ := hc
  have hx : x ≠ x + 1 := fun h => h1 (by linear_combination -h)
  obtain ⟨y, hyo, hocc, hyex, hadj⟩ : ∃ y, ta_oth x (c j) = y ∧ (∀ l, c l = c j ∨ c l = y) ∧
      (∃ l, c l = y) ∧ (y = c j + 1 ∨ y = c j - 1) := by
    rcases hall j with hj | hj
    · refine ⟨x + 1, by unfold ta_oth; rw [ite_eq_left hj], fun l => by rw [hj]; exact hall l,
        ⟨l1, hl1⟩, Or.inl (by rw [hj])⟩
    · refine ⟨x, by unfold ta_oth; rw [ite_eq_right (by rw [hj]; exact Ne.symm hx)],
        fun l => by rw [hj]; exact (hall l).symm, ⟨l0, hl0⟩, Or.inr (by rw [hj]; ring)⟩
  have ho := ta_orient_pair h1 h2 c j y hocc hyex hadj
  exact ⟨by rw [hyo, ← ho], ta_view_canon c _ _ (by rw [← ho]; exact hocc) ⟨j, rfl⟩
    (by rw [← ho]; exact hyex)⟩

/-- In a `ta_PairOK x c` configuration, the destination of robot `j` under orientation `ta_orient c j` is `c j` plus `sign (ta_orient c j)` times the delta of the rule answer on the canonical view `ta_Vc n`. -/
theorem ta_dest_pair {n : ℕ} (h1 : (1 : ZMod n) ≠ 0) (h2 : (2 : ZMod n) ≠ 0) (alg : RingProgram)
    {x : ZMod n} (c : Fin alg.robots → ZMod n) (hc : ta_PairOK x c) (j : Fin alg.robots) :
    dest .none alg c (ta_orient c j) j =
      c j + sign (ta_orient c j) * (alg.move n (ta_Vc n)).delta := by
  unfold dest; rw [(ta_pair_view h1 h2 c hc j).2]

/-! ## 3. Parities -/

/-- The node of parity `m`. -/
def ta_node {n : ℕ} (x : ZMod n) (m : ℕ) : ZMod n := if m % 2 = 0 then x else x + 1

/-- The node of parity `m` is one of the two nodes of the pair: `ta_node x m` is `x` when `m` is even and `x + 1` when `m` is odd. -/
theorem ta_node_cases {n : ℕ} (x : ZMod n) (m : ℕ) : ta_node x m = x ∨ ta_node x m = x + 1 := by
  unfold ta_node; split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Successor parity flips the node: `ta_node x (m + 1)` is the other node `ta_oth x (ta_node x m)`, using `x ≠ x + 1` to distinguish the two cases. -/
theorem ta_node_succ {n : ℕ} {x : ZMod n} (hx : x ≠ x + 1) (m : ℕ) :
    ta_node x (m + 1) = ta_oth x (ta_node x m) := by
  unfold ta_node ta_oth
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · rw [ite_eq_left h, ite_eq_right (show ¬ (m + 1) % 2 = 0 by omega), ite_eq_left (rfl : x = x)]
  · rw [ite_eq_right (show ¬ m % 2 = 0 by omega), ite_eq_left (show (m + 1) % 2 = 0 by omega),
      ite_eq_right (Ne.symm hx)]

/-- Nodes of opposite parity are different: if `m % 2 ≠ m' % 2` then `ta_node x m ≠ ta_node x m'`, using `x ≠ x + 1`. -/
theorem ta_node_ne {n : ℕ} {x : ZMod n} (hx : x ≠ x + 1) {m m' : ℕ} (h : m % 2 ≠ m' % 2) :
    ta_node x m ≠ ta_node x m' := by
  unfold ta_node
  rcases Nat.mod_two_eq_zero_or_one m with a | a <;>
    rcases Nat.mod_two_eq_zero_or_one m' with b | b
  · exact absurd (a.trans b.symm) h
  · rw [ite_eq_left a, ite_eq_right (show ¬ m' % 2 = 0 by omega)]; exact hx
  · rw [ite_eq_right (show ¬ m % 2 = 0 by omega), ite_eq_left b]; exact Ne.symm hx
  · exact absurd (a.trans b.symm) h

/-- The parity of the start of robot `j`: `0` on `x`, `1` on `x + 1`. -/
def ta_bit {n k : ℕ} (x : ZMod n) (c : Fin k → ZMod n) (j : Fin k) : ℕ := if c j = x then 0 else 1

/-- The start parity `ta_bit x c j` is `0` or `1` by definition, hence at most `1`. -/
theorem ta_bit_le {n k : ℕ} (x : ZMod n) (c : Fin k → ZMod n) (j : Fin k) : ta_bit x c j ≤ 1 := by
  unfold ta_bit; split_ifs <;> omega

/-- The node of parity `ta_bit x c j` recovers the start position `c j`, provided every robot stands on `x` or `x + 1`. -/
theorem ta_node_bit {n k : ℕ} (x : ZMod n) (c : Fin k → ZMod n) (hall : ∀ l, c l = x ∨ c l = x + 1)
    (j : Fin k) : ta_node x (ta_bit x c j) = c j := by
  unfold ta_node ta_bit
  by_cases h : c j = x
  · rw [ite_eq_left h, ite_eq_left (by norm_num : 0 % 2 = 0), h]
  · rcases hall j with h' | h'
    · exact absurd h' h
    · rw [ite_eq_right h, ite_eq_right (by norm_num : ¬ 1 % 2 = 0), h']

/-! ## 4. The round-robin order -/

/-- The number of activations of the robot in place `j` of the order before round `t`. -/
def ta_flips (k j t : ℕ) : ℕ := t / k + (if j < t % k then 1 else 0)

/-- The robot in place `t % k` of the round-robin order is activated in round `t`, so its activation count `ta_flips k (t % k) ·` increases by exactly `1` from `t` to `t + 1`. -/
theorem ta_flips_self (k t : ℕ) (hk1 : 1 < k) :
    ta_flips k (t % k) (t + 1) = ta_flips k (t % k) t + 1 := by
  have hk : 0 < k := by omega
  unfold ta_flips
  have h1 := Nat.div_add_mod t k
  have h2 := Nat.div_add_mod (t + 1) k
  have h3 := Nat.mod_lt t hk
  have h4 := Nat.mod_lt (t + 1) hk
  rcases Nat.lt_or_ge (t % k + 1) k with h | h
  · have e1 : (t + 1) % k = t % k + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega), Nat.mod_eq_of_lt h]
    have e2 : (t + 1) / k = t / k := by
      have : k * ((t + 1) / k) = k * (t / k) := by omega
      exact Nat.eq_of_mul_eq_mul_left hk this
    rw [e1, e2]; simp
  · have e1 : (t + 1) % k = 0 := by
      have : t % k = k - 1 := by omega
      rw [Nat.add_mod, this, show 1 % k = 1 from Nat.mod_eq_of_lt (by omega),
        show k - 1 + 1 = k by omega, Nat.mod_self]
    have e2 : (t + 1) / k = t / k + 1 := by
      have : k * ((t + 1) / k) = k * (t / k + 1) := by rw [mul_add]; omega
      exact Nat.eq_of_mul_eq_mul_left hk this
    rw [e1, e2]; simp

/-- A robot `j` in place `j < k` other than the activated place `t % k` is not activated in round `t`, so its activation count `ta_flips k j ·` is unchanged from `t` to `t + 1`. -/
theorem ta_flips_other (k t j : ℕ) (hk1 : 1 < k) (hj : j < k) (hne : j ≠ t % k) :
    ta_flips k j (t + 1) = ta_flips k j t := by
  have hk : 0 < k := by omega
  unfold ta_flips
  have h1 := Nat.div_add_mod t k
  have h2 := Nat.div_add_mod (t + 1) k
  have h3 := Nat.mod_lt t hk
  rcases Nat.lt_or_ge (t % k + 1) k with h | h
  · have e1 : (t + 1) % k = t % k + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega), Nat.mod_eq_of_lt h]
    have e2 : (t + 1) / k = t / k := by
      have : k * ((t + 1) / k) = k * (t / k) := by omega
      exact Nat.eq_of_mul_eq_mul_left hk this
    rw [e1, e2]
    by_cases hlt : j < t % k
    · rw [ite_eq_left hlt, ite_eq_left (by omega)]
    · rw [ite_eq_right hlt, ite_eq_right (by omega)]
  · have e1 : (t + 1) % k = 0 := by
      have : t % k = k - 1 := by omega
      rw [Nat.add_mod, this, show 1 % k = 1 from Nat.mod_eq_of_lt (by omega),
        show k - 1 + 1 = k by omega, Nat.mod_self]
    have e2 : (t + 1) / k = t / k + 1 := by
      have : k * ((t + 1) / k) = k * (t / k + 1) := by rw [mul_add]; omega
      exact Nat.eq_of_mul_eq_mul_left hk this
    rw [e1, e2, ite_eq_right (by omega), ite_eq_left (by omega)]

/-- An order that starts with three given distinct robots. -/
theorem ta_perm_three {k : ℕ} (hk : 3 ≤ k) (a b d : Fin k) (hab : a ≠ b) (had : a ≠ d)
    (hbd : b ≠ d) :
    ∃ π : Equiv.Perm (Fin k), π ⟨0, by omega⟩ = a ∧ π ⟨1, by omega⟩ = b ∧ π ⟨2, by omega⟩ = d := by
  have step : ∀ (ρ : Equiv.Perm (Fin k)) (i y : Fin k), (ρ * Equiv.swap i (ρ.symm y)) i = y ∧
      ∀ m, m ≠ i → ρ m ≠ y → (ρ * Equiv.swap i (ρ.symm y)) m = ρ m := by
    intro ρ i y
    refine ⟨by simp [Equiv.Perm.mul_apply], fun m hmi hmy => ?_⟩
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hmi
      (fun h => hmy (by rw [h, Equiv.apply_symm_apply]))]
  have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by intro h; simp [Fin.ext_iff] at h
  have h02 : (⟨0, by omega⟩ : Fin k) ≠ ⟨2, by omega⟩ := by intro h; simp [Fin.ext_iff] at h
  have h12 : (⟨1, by omega⟩ : Fin k) ≠ ⟨2, by omega⟩ := by intro h; simp [Fin.ext_iff] at h
  obtain ⟨ρ1, h1a⟩ : ∃ ρ : Equiv.Perm (Fin k), ρ ⟨0, by omega⟩ = a :=
    ⟨_, (step 1 ⟨0, by omega⟩ a).1⟩
  obtain ⟨ρ2, h2b, h2a⟩ : ∃ ρ : Equiv.Perm (Fin k), ρ ⟨1, by omega⟩ = b ∧ ρ ⟨0, by omega⟩ = a :=
    ⟨_, (step ρ1 ⟨1, by omega⟩ b).1,
      by rw [(step ρ1 ⟨1, by omega⟩ b).2 _ h01 (by rw [h1a]; exact hab), h1a]⟩
  exact ⟨_, by rw [(step ρ2 ⟨2, by omega⟩ d).2 _ h02 (by rw [h2a]; exact had), h2a],
    by rw [(step ρ2 ⟨2, by omega⟩ d).2 _ h12 (by rw [h2b]; exact hbd), h2b],
    (step ρ2 ⟨2, by omega⟩ d).1⟩

/-- The robot activated in round `t`: the robot in place `t mod k` of the order `π`. -/
def ta_act (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) (t : ℕ) : Fin k :=
  π ⟨t % k, Nat.mod_lt _ hk⟩

/-! ## 5. The run -/

/-- The positions of the run: round robin in the order `π`, orientations `orient`. -/
def ta_pos (alg : RingProgram) (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots)) {n : ℕ}
    (c0 : Fin alg.robots → ZMod n) : ℕ → Fin alg.robots → ZMod n
  | 0 => c0
  | t + 1 => Function.update (ta_pos alg hk π c0 t) (ta_act alg.robots hk π t)
      (dest .none alg (ta_pos alg hk π c0 t)
        (ta_orient (ta_pos alg hk π c0 t) (ta_act alg.robots hk π t))
        (ta_act alg.robots hk π t))

theorem ta_pos_succ (alg : RingProgram) (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots))
    {n : ℕ} (c0 : Fin alg.robots → ZMod n) (t : ℕ) :
    ta_pos alg hk π c0 (t + 1) = Function.update (ta_pos alg hk π c0 t) (ta_act alg.robots hk π t)
      (dest .none alg (ta_pos alg hk π c0 t)
        (ta_orient (ta_pos alg hk π c0 t) (ta_act alg.robots hk π t))
        (ta_act alg.robots hk π t)) := rfl

/-- The explicit run when the rule steps toward the other node. -/
def ta_posF {n k : ℕ} (x : ZMod n) (β : Fin k → ℕ) (π : Equiv.Perm (Fin k)) (t : ℕ) (j : Fin k) :
    ZMod n :=
  ta_node x (β j + ta_flips k (π.symm j).val t)

/-- **The parity argument**: two robots in consecutive places of the order with equally many
activations stand on different nodes. -/
theorem ta_posF_split {n k : ℕ} (hk : 3 ≤ k) {x : ZMod n} (hx : x ≠ x + 1) (β : Fin k → ℕ)
    (hβ : ∀ j, β j ≤ 1) (π : Equiv.Perm (Fin k)) (a b d : Fin k)
    (ha : π ⟨0, by omega⟩ = a) (hb : π ⟨1, by omega⟩ = b) (hd : π ⟨2, by omega⟩ = d)
    (had : β a = β d) (hab : β a ≠ β b) (t : ℕ) :
    ∃ i j, ta_posF x β π t i ≠ ta_posF x β π t j := by
  have e0 : (π.symm a).val = 0 := by rw [← ha, Equiv.symm_apply_apply]
  have e1 : (π.symm b).val = 1 := by rw [← hb, Equiv.symm_apply_apply]
  have e2 : (π.symm d).val = 2 := by rw [← hd, Equiv.symm_apply_apply]
  have := hβ a; have := hβ b; have := hβ d
  by_cases hr : t % k = 1
  · refine ⟨b, d, ta_node_ne hx ?_⟩
    rw [e1, e2]; unfold ta_flips; split_ifs <;> omega
  · refine ⟨a, b, ta_node_ne hx ?_⟩
    rw [e0, e1]; unfold ta_flips; split_ifs <;> omega

theorem ta_posF_ok {n k : ℕ} (hk : 3 ≤ k) {x : ZMod n} (hx : x ≠ x + 1) (β : Fin k → ℕ)
    (hβ : ∀ j, β j ≤ 1) (π : Equiv.Perm (Fin k)) (a b d : Fin k)
    (ha : π ⟨0, by omega⟩ = a) (hb : π ⟨1, by omega⟩ = b) (hd : π ⟨2, by omega⟩ = d)
    (had : β a = β d) (hab : β a ≠ β b) (t : ℕ) : ta_PairOK x (ta_posF x β π t) := by
  obtain ⟨i, j, hij⟩ := ta_posF_split hk hx β hβ π a b d ha hb hd had hab t
  exact ta_pairOK_of (fun l => ta_node_cases x _) i j hij

theorem ta_stay_pos {alg : RingProgram} (hk0 : 0 < alg.robots) {n : ℕ} (h1 : (1 : ZMod n) ≠ 0)
    (h2 : (2 : ZMod n) ≠ 0) (π : Equiv.Perm (Fin alg.robots)) {x : ZMod n}
    (c0 : Fin alg.robots → ZMod n) (hP0 : ta_PairOK x c0) (hm : alg.move n (ta_Vc n) = .stay) :
    ∀ t, ta_pos alg hk0 π c0 t = c0 := by
  intro t; induction t with
  | zero => rfl
  | succ t ih =>
    rw [ta_pos_succ, ih, ta_dest_pair h1 h2 alg c0 hP0, hm]
    simp [Move.delta]

theorem ta_fwd_pos {alg : RingProgram} (hk : 3 ≤ alg.robots) (hk0 : 0 < alg.robots) {n : ℕ}
    (h1 : (1 : ZMod n) ≠ 0) (h2 : (2 : ZMod n) ≠ 0) (π : Equiv.Perm (Fin alg.robots))
    {x : ZMod n} (c0 : Fin alg.robots → ZMod n) (β : Fin alg.robots → ℕ)
    (hF : ∀ t, ta_PairOK x (ta_posF x β π t)) (hF0 : ta_posF x β π 0 = c0)
    (hm : alg.move n (ta_Vc n) = .fwd) :
    ∀ t, ta_pos alg hk0 π c0 t = ta_posF x β π t := by
  have hx : x ≠ x + 1 := fun h => h1 (by linear_combination -h)
  intro t; induction t with
  | zero => exact hF0.symm
  | succ t ih =>
    rw [ta_pos_succ, ih, ta_dest_pair h1 h2 alg _ (hF t), hm]
    funext j
    by_cases hj : j = ta_act alg.robots hk0 π t
    · subst hj
      rw [Function.update_self, show (Move.fwd).delta = (1 : ZMod n) from rfl, mul_one,
        (ta_pair_view h1 h2 _ (hF t) _).1]
      unfold ta_posF ta_act
      simp only [Equiv.symm_apply_apply]
      rw [ta_flips_self _ _ (by omega), ← add_assoc, ta_node_succ hx]
    · rw [Function.update_of_ne hj]
      unfold ta_posF
      rw [ta_flips_other _ _ _ (by omega) (π.symm j).isLt
        (fun h => hj ((Equiv.symm_apply_eq π).mp (Fin.ext h)))]

theorem ta_bwd_step {n : ℕ} (h1 : (1 : ZMod n) ≠ 0) (h2 : (2 : ZMod n) ≠ 0) (alg : RingProgram)
    (hk : 3 ≤ alg.robots) (hm : alg.move n (ta_Vc n) = .bwd)
    (c : Fin alg.robots → ZMod n) (hc : ¬ Gathered c) (j : Fin alg.robots) :
    ¬ Gathered (Function.update c j (dest .none alg c (ta_orient c j) j)) := by
  intro hg
  set y := dest .none alg c (ta_orient c j) j with hydef
  have hother : ∀ l, l ≠ j → c l = y := fun l hl => by
    have := hg l j
    rwa [Function.update_of_ne hl, Function.update_self] at this
  obtain ⟨l₀, hl₀⟩ : ∃ l, l ≠ j := by
    by_cases h : j.val = 0
    · exact ⟨⟨1, by omega⟩, fun h' => by rw [← h'] at h; simp at h⟩
    · exact ⟨⟨0, by omega⟩, fun h' => by rw [← h'] at h; simp at h⟩
  have hpy : c j ≠ y := by
    intro hp; apply hc; intro l l'
    have e : ∀ i, c i = y := fun i => by
      by_cases hi : i = j
      · rw [hi]; exact hp
      · exact hother i hi
    rw [e l, e l']
  have hocc : ∀ l, c l = c j ∨ c l = y := fun l => by
    by_cases hl : l = j
    · left; rw [hl]
    · right; exact hother l hl
  have hadj : y = c j + 1 ∨ y = c j - 1 := by
    have hs : (sign (ta_orient c j) : ZMod n) = 1 ∨ (sign (ta_orient c j) : ZMod n) = -1 := by
      unfold sign; split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hd : ∀ mv : Move, (mv.delta : ZMod n) = 0 ∨ (mv.delta : ZMod n) = 1 ∨
        (mv.delta : ZMod n) = -1 := by
      intro mv; cases mv
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hy' : y = c j + sign (ta_orient c j) *
        (alg.move n (view .none c (c j) (ta_orient c j))).delta := rfl
    rcases hs with hs | hs <;>
      rcases hd (alg.move n (view .none c (c j) (ta_orient c j))) with hd | hd | hd <;>
      rw [hs, hd] at hy'
    · exact absurd (show c j = y by rw [hy']; ring) hpy
    · left; rw [hy']; ring
    · right; rw [hy']; ring
    · exact absurd (show c j = y by rw [hy']; ring) hpy
    · right; rw [hy']; ring
    · left; rw [hy']; ring
  have ho := ta_orient_pair h1 h2 c j y hocc ⟨l₀, hother l₀ hl₀⟩ hadj
  have hv := ta_view_canon c (c j) (ta_orient c j) (by rw [← ho]; exact hocc) ⟨j, rfl⟩
    (by rw [← ho]; exact ⟨l₀, hother l₀ hl₀⟩)
  have hb : y = c j + sign (ta_orient c j) * (Move.bwd).delta := by
    rw [hydef]; unfold dest; rw [hv, hm]
  have hss := sign_mul_self (n := n) (ta_orient c j)
  have e : c j + sign (ta_orient c j) * (-1) = c j + sign (ta_orient c j) := hb.symm.trans ho
  exact h2 (by linear_combination (-sign (ta_orient c j)) * e - 2 * hss)

theorem ta_pos_never {alg : RingProgram} (hk : 3 ≤ alg.robots) (hk0 : 0 < alg.robots) {n : ℕ}
    (h1 : (1 : ZMod n) ≠ 0) (h2 : (2 : ZMod n) ≠ 0) (π : Equiv.Perm (Fin alg.robots))
    {x : ZMod n} (c0 : Fin alg.robots → ZMod n) (β : Fin alg.robots → ℕ)
    (hc0 : ¬ Gathered c0) (hP0 : ta_PairOK x c0)
    (hF : ∀ t, ta_PairOK x (ta_posF x β π t)) (hF0 : ta_posF x β π 0 = c0) :
    ∀ t, ¬ Gathered (ta_pos alg hk0 π c0 t) := by
  have hx : x ≠ x + 1 := fun h => h1 (by linear_combination -h)
  rcases hm : alg.move n (ta_Vc n) with _ | _ | _
  · intro t; rw [ta_stay_pos hk0 h1 h2 π c0 hP0 hm t]; exact hc0
  · intro t; rw [ta_fwd_pos hk hk0 h1 h2 π c0 β hF hF0 hm t]; exact ta_pair_not_gathered hx (hF t)
  · intro t; induction t with
    | zero => exact hc0
    | succ t ih => rw [ta_pos_succ]; exact ta_bwd_step h1 h2 alg hk hm _ ih _

/-- **Two adjacent occupied nodes, k >= 3, every ring** ([Navarra2025Oblivious] Theorem III.2 i) (p.3)). -/
theorem twoAdjacent_never (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h3 : 3 ≤ alg.robots) (hng : ¬ Gathered (w.start alg.robots))
    (hc : Models.onTwoAdjacent (w.start alg.robots)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  have h1 : (1 : ZMod w.n) ≠ 0 := ta_one_ne w.three_le
  have h2 : (2 : ZMod w.n) ≠ 0 := two_ne_zero_of_three_le w.three_le
  have hk0 : 0 < alg.robots := by omega
  obtain ⟨x, hall⟩ := hc
  have hx : x ≠ x + 1 := fun h => h1 (by linear_combination -h)
  obtain ⟨i, j, hij⟩ : ∃ i j, w.start alg.robots i ≠ w.start alg.robots j := by
    simp only [Gathered, not_forall] at hng; exact hng
  have hP0 : ta_PairOK x (w.start alg.robots) := ta_pairOK_of hall i j hij
  set β := ta_bit x (w.start alg.robots) with hβdef
  have hβ : ∀ l, β l ≤ 1 := ta_bit_le x _
  obtain ⟨l, l', hll'⟩ : ∃ l l', β l ≠ β l' := by
    by_contra hcon
    push Not at hcon
    exact hij (by
      rw [← ta_node_bit x _ hall i, ← ta_node_bit x _ hall j]; exact congrArg (ta_node x) (hcon i j))
  obtain ⟨m, hml, hml'⟩ : ∃ m : Fin alg.robots, m ≠ l ∧ m ≠ l' := by
    by_contra hcon
    push Not at hcon
    have a0 := hcon ⟨0, by omega⟩
    have a1 := hcon ⟨1, by omega⟩
    have a2 := hcon ⟨2, by omega⟩
    simp only [ne_eq, Fin.ext_iff] at a0 a1 a2
    omega
  obtain ⟨a, b, d, hab, had, hbd, hβad, hβab⟩ : ∃ a b d : Fin alg.robots,
      a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ β a = β d ∧ β a ≠ β b := by
    have := hβ l; have := hβ l'; have := hβ m
    by_cases hb : β m = β l
    · exact ⟨l, l', m, fun h => hll' (by rw [h]), Ne.symm hml, Ne.symm hml', hb.symm, hll'⟩
    · exact ⟨l', l, m, fun h => hll' (by rw [h]), Ne.symm hml', Ne.symm hml, by omega,
        Ne.symm hll'⟩
  obtain ⟨π, hπa, hπb, hπd⟩ := ta_perm_three h3 a b d hab had hbd
  have hF := ta_posF_ok h3 hx β hβ π a b d hπa hπb hπd hβad hβab
  have hF0 : ta_posF x β π 0 = w.start alg.robots := by
    funext j
    unfold ta_posF ta_flips
    simp only [Nat.zero_div, Nat.zero_mod, Nat.not_lt_zero, ite_false, add_zero]
    exact ta_node_bit x _ hall j
  refine ⟨{ pos := ta_pos alg hk0 π (w.start alg.robots)
            active := fun t => {ta_act alg.robots hk0 π t}
            orient := fun t j => ta_orient (ta_pos alg hk0 π (w.start alg.robots) t) j
            start := rfl
            step_active := ?_
            step_idle := ?_
            sched := ?_ },
    not_gathers_of_forall (ta_pos_never h3 hk0 h1 h2 π _ β hng hP0 hF hF0)⟩
  · intro t j hj
    have hj' : j = ta_act alg.robots hk0 π t := hj
    subst hj'
    rw [hm, ta_pos_succ, Function.update_self]
  · intro t j hj
    have hj' : j ≠ ta_act alg.robots hk0 π t := hj
    rw [ta_pos_succ, Function.update_of_ne hj']
  · rw [hs, ho]
    refine ⟨⟨fun t => ⟨ta_act alg.robots hk0 π t, rfl⟩, fun r t => ?_⟩, ⟨π, fun t r hr => ?_⟩⟩
    · refine ⟨alg.robots * t + (π.symm r).val,
        le_trans (Nat.le_mul_of_pos_left t hk0) (Nat.le_add_right _ _), ?_⟩
      show r = ta_act alg.robots hk0 π _
      unfold ta_act
      refine (Equiv.symm_apply_eq π).mp (Fin.ext ?_)
      show (π.symm r).val = (alg.robots * t + (π.symm r).val) % alg.robots
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (π.symm r).isLt]
    · show ({ta_act alg.robots hk0 π t} : Set (Fin alg.robots)) = {π r}
      unfold ta_act
      rw [show (⟨t % alg.robots, Nat.mod_lt _ hk0⟩ : Fin alg.robots) = r from Fin.ext hr]

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
