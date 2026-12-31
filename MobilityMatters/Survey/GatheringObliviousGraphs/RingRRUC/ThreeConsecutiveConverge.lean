module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.MnPlaceLt
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.CvVtX1Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers11
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.MnSchedOkCommon

@[expose] public section

/-!
# Three consecutive occupied nodes: the case `Converge` of the rule's answers

Piece of hub task 1370 (`RingRRUC.threeConsecutive_never`, [Navarra2025Oblivious] Theorem III.2 ii)
p.3-4).  Views named below (frame `z`, orientation `o`, node `p + sign o * z`): `S = {-1,0,1}`
(the centre robot), `E = {0,1,2}`, `E' = {0,-1,-2}` (an end robot facing the centre / away),
`T = {0,1}`, `T' = {0,-1}` (a robot on two adjacent occupied nodes).

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.2 ii), rule case Converge | `threeConsecutive_converge` | PROVED |

Proof (hub task 1386).  The start occupies exactly `x − 1, x, x + 1`; call its robots `A`, `B`, `C`
by node.  The adversary fixes the round-robin order that sorts the robots by node (`A` first,
then `B`, then `C`: `Tuple.sort` of the key `0, 1, 2`, `cv_place_lt`).  In the first epoch each
`A` robot, on its turn, sees `E` or `E'` (the occupancy is still `x − 1, x, x + 1`: it stands on
`x − 1` itself and no `B`, `C` robot has moved yet) and the adversary gives it the orientation
under which the rule moves it in (`hin`).  From then on all robots stand on `x, x + 1`, both
occupied, and the adversary gives every activated robot the orientation under which it sees the
view of `hT` (`T` or `T'`) whose answer is *toward the other node* or *stay*.

* stay: the `B` robots stay on `x` and the `C` robots on `x + 1` for ever;
* toward: every activation flips the robot to the other node, so after `f` activations a robot
  stands on the node of parity `bit + f` (`bit` = `1, 0, 1` for `A`, `B`, `C`; an `A` robot is on
  `x − 1` before its first activation).  In round `t` with `r = t mod k`, if the first `B` robot
  of the order has place `< r`, an `A` robot and it have both moved `t / k + 1` times and stand
  on different nodes; otherwise that `B` robot and a `C` robot have both moved `t / k` times and
  stand on different nodes (`cv_P_split`).

So two robots stand on different nodes in every round, and the run never gathers.  The explicit
positions are `cv_P`, the orientations `cv_orient`; `cv_step` checks the rule's moves against them.
The argument holds for every team `k` (the paper writes it for `k = 3` and says it extends).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## Views -/

/-- The view `E` (an end robot facing the centre). -/
def cv_E (n : ℕ) : ZMod n → ℕ := fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0
/-- The view `E'` (an end robot facing away). -/
def cv_E' (n : ℕ) : ZMod n → ℕ := fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0
/-- The view `T` (two adjacent occupied nodes, facing the other one). -/
def cv_T (n : ℕ) : ZMod n → ℕ := fun z => if z = 0 ∨ z = 1 then 1 else 0
/-- The view `T'` (two adjacent occupied nodes, facing away). -/
def cv_T' (n : ℕ) : ZMod n → ℕ := fun z => if z = 0 ∨ z = -1 then 1 else 0

/-- The old name of `view_eq_ite_of_iff`, kept because files of other tasks use it. -/
theorem cv_view_of {n k : ℕ} (c : Fin k → ZMod n) (p : ZMod n) (o : Bool) (V : ZMod n → Prop)
    [DecidablePred V] (hV : ∀ z, (∃ l, c l = p + sign o * z) ↔ V z) :
    view .none c p o = fun z => if V z then 1 else 0 :=
  view_eq_ite_of_iff c p o V hV

/-- If the occupied nodes of `c` are exactly `x - 1`, `x` and `x + 1` (`hocc`), then a robot at `x - 1` with orientation `o` sees `cv_E n` when `o = true` and `cv_E' n` when `o = false`: facing forward it sees the occupied offsets `0, 1, 2`, and facing backward it sees `0, -1, -2`. -/
theorem cv_vIn {n k : ℕ} {c : Fin k → ZMod n} {x : ZMod n}
    (hocc : ∀ y, (∃ l, c l = y) ↔ (y = x - 1 ∨ y = x ∨ y = x + 1)) (o : Bool) :
    view .none c (x - 1) o = cond o (cv_E n) (cv_E' n) := by
  cases o
  · exact cv_view_of c (x - 1) false (fun z => z = 0 ∨ z = -1 ∨ z = -2) (fun z => by
      rw [hocc, show (sign false : ZMod n) = -1 from rfl]
      constructor <;> rintro (h | h | h) <;>
        first
        | (left; linear_combination h)
        | (right; left; linear_combination h)
        | (right; right; linear_combination h)
        | (left; linear_combination -h)
        | (right; left; linear_combination -h)
        | (right; right; linear_combination -h))
  · exact cv_view_of c (x - 1) true (fun z => z = 0 ∨ z = 1 ∨ z = 2) (fun z => by
      rw [hocc, show (sign true : ZMod n) = 1 from rfl]
      constructor <;> rintro (h | h | h) <;>
        first
        | (left; linear_combination h)
        | (right; left; linear_combination h)
        | (right; right; linear_combination h))

/-- If the occupied nodes of `c` are exactly `x` and `x + 1` (`hocc`), then a robot at `x` with orientation `u` sees `cv_T n` when `u = true` and `cv_T' n` when `u = false`: facing forward it sees the occupied offsets `0, 1`, and facing backward it sees `0, -1`. -/
theorem cv_vT_x {n k : ℕ} {c : Fin k → ZMod n} {x : ZMod n}
    (hocc : ∀ y, (∃ l, c l = y) ↔ (y = x ∨ y = x + 1)) (u : Bool) :
    view .none c x u = cond u (cv_T n) (cv_T' n) := MobilityMatters.Survey.GatheringObliviousGraphs.Shared.vT_x hocc u

/-- If the occupied nodes of `c` are exactly `x` and `x + 1` (`hocc`), then a robot at `x + 1` with the flipped orientation `!u` sees the same view as a robot at `x` with orientation `u`: `cv_T n` when `u = true` and `cv_T' n` when `u = false`. -/
theorem cv_vT_x1 {n k : ℕ} {c : Fin k → ZMod n} {x : ZMod n}
    (hocc : ∀ y, (∃ l, c l = y) ↔ (y = x ∨ y = x + 1)) (u : Bool) :
    view .none c (x + 1) (!u) = cond u (cv_T n) (cv_T' n) := MobilityMatters.Survey.GatheringObliviousGraphs.Shared.vT_x1 hocc u

/-- If every `c l` lies in `{x - 1, x, x + 1}` (`hall`) and each of those three nodes is occupied by some robot (`hL`, `hM`, `hR`), then the occupied nodes of `c` are exactly `x - 1`, `x` and `x + 1`. -/
theorem cv_occ3 {n k : ℕ} {c : Fin k → ZMod n} {x : ZMod n}
    (hall : ∀ l, c l = x - 1 ∨ c l = x ∨ c l = x + 1) (hL : ∃ l, c l = x - 1)
    (hM : ∃ l, c l = x) (hR : ∃ l, c l = x + 1) :
    ∀ y, (∃ l, c l = y) ↔ (y = x - 1 ∨ y = x ∨ y = x + 1) := by
  intro y
  constructor
  · rintro ⟨l, rfl⟩
    exact hall l
  · rintro (rfl | rfl | rfl) <;> assumption

/-- If every `c l` lies in `{x, x + 1}` (`hall`) and the robots `i` and `j` stand on different nodes (`hij : c i ≠ c j`), then both nodes are occupied, so the occupied nodes of `c` are exactly `x` and `x + 1`. -/
theorem cv_occ2 {n k : ℕ} {c : Fin k → ZMod n} {x : ZMod n}
    (hall : ∀ l, c l = x ∨ c l = x + 1) (i j : Fin k) (hij : c i ≠ c j) :
    ∀ y, (∃ l, c l = y) ↔ (y = x ∨ y = x + 1) := by
  intro y
  constructor
  · rintro ⟨l, rfl⟩
    exact hall l
  · rintro (rfl | rfl)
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

/-! ## Parities and the round-robin order -/

/-- The node of parity `m`. -/
def cv_node {n : ℕ} (x : ZMod n) (m : ℕ) : ZMod n := if m % 2 = 0 then x else x + 1

/-- `cv_node x m` is `x` when `m` is even and `x + 1` when `m` is odd, so it is one of those two nodes. -/
theorem cv_node_cases {n : ℕ} (x : ZMod n) (m : ℕ) : cv_node x m = x ∨ cv_node x m = x + 1 := by
  unfold cv_node
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Successor toggles the parity defining `cv_node`: if `cv_node x m = x` then `cv_node x (m + 1) = x + 1`, and otherwise, using `hx : x ≠ x + 1`, it is `x`. -/
theorem cv_node_succ {n : ℕ} {x : ZMod n} (hx : x ≠ x + 1) (m : ℕ) :
    cv_node x (m + 1) = if cv_node x m = x then x + 1 else x := by
  unfold cv_node
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · rw [ite_eq_left h, ite_eq_right (show ¬ (m + 1) % 2 = 0 by omega), ite_eq_left rfl]
  · rw [ite_eq_right (show ¬ m % 2 = 0 by omega), ite_eq_left (show (m + 1) % 2 = 0 by omega),
      ite_eq_right (Ne.symm hx)]

/-- With `hx : x ≠ x + 1`, indices `m` and `m'` of different parity give different nodes: one is `x` and the other is `x + 1`. -/
theorem cv_node_ne {n : ℕ} {x : ZMod n} (hx : x ≠ x + 1) {m m' : ℕ} (h : m % 2 ≠ m' % 2) :
    cv_node x m ≠ cv_node x m' := by
  unfold cv_node
  rcases Nat.mod_two_eq_zero_or_one m with a | a <;>
    rcases Nat.mod_two_eq_zero_or_one m' with b | b
  · exact absurd (a.trans b.symm) h
  · rw [ite_eq_left a, ite_eq_right (show ¬ m' % 2 = 0 by omega)]; exact hx
  · rw [ite_eq_right (show ¬ m % 2 = 0 by omega), ite_eq_left b]; exact Ne.symm hx
  · exact absurd (a.trans b.symm) h

/-- The number of activations of the robot in place `i` of the order before round `t`. -/
def cv_flips (k i t : ℕ) : ℕ := t / k + (if i < t % k then 1 else 0)

/-- For `1 < k`, the robot in place `t % k` — the one activated at round `t` — has one more activation before round `t + 1` than before round `t`: `cv_flips k (t % k) (t + 1) = cv_flips k (t % k) t + 1`. -/
theorem cv_flips_self (k t : ℕ) (hk1 : 1 < k) :
    cv_flips k (t % k) (t + 1) = cv_flips k (t % k) t + 1 := by
  have hk : 0 < k := by omega
  unfold cv_flips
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

/-- For `1 < k`, a robot in place `j < k` other than the one activated at round `t` (`j ≠ t % k`) has the same activation count before round `t + 1` as before round `t`. -/
theorem cv_flips_other (k t j : ℕ) (hk1 : 1 < k) (hj : j < k) (hne : j ≠ t % k) :
    cv_flips k j (t + 1) = cv_flips k j t := by
  have hk : 0 < k := by omega
  unfold cv_flips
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

/-- The sorting order puts a robot of smaller key in an earlier place. -/
theorem cv_place_lt {k : ℕ} (key : Fin k → ℕ) (i j : Fin k) (h : key i < key j) :
    ((Tuple.sort key).symm i).val < ((Tuple.sort key).symm j).val := by
  exact Shared.sort_place_lt key i j h

/-- The round-robin schedule of the order `π`. -/
abbrev cv_sched (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) : Schedule.RoundSchedule (Fin k) :=
  Shared.rr_sched k hk π

/-- With `0 < k`, the cyclic schedule `cv_sched k hk π`, which activates the single robot `π ⟨t % k, _⟩` at round `t`, is sequential and is round-robin in the order `π`. -/
theorem cv_sched_ok (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    Schedule.IsSequential (cv_sched k hk π) ∧ RoundRobin (cv_sched k hk π) :=
  Shared.rr_sched_ok k hk π

/-! ## The adversary's run -/

/-- The key of a robot: `0, 1, 2` on `x − 1, x, x + 1`. -/
def cv_key {n k : ℕ} (s : Fin k → ZMod n) (x : ZMod n) (j : Fin k) : ℕ :=
  if s j = x - 1 then 0 else if s j = x then 1 else 2

/-- The parity offset: the number of activations (toward), or a constant (stay). -/
def cv_g {k : ℕ} : Bool → (Fin k → ℕ) → Fin k → ℕ → ℕ
  | true, _, _, f => f
  | false, key, j, _ => if key j = 0 then 1 else 0

/-- The positions of the run. -/
def cv_P {n k : ℕ} (x : ZMod n) (key : Fin k → ℕ) (π : Equiv.Perm (Fin k)) (τ : Bool) (t : ℕ)
    (j : Fin k) : ZMod n :=
  if key j = 0 ∧ cv_flips k (π.symm j).val t = 0 then x - 1
  else cv_node x ((if key j = 1 then 0 else 1) + cv_g τ key j (cv_flips k (π.symm j).val t))

/-- The orientations of the run. -/
def cv_orient {n k : ℕ} (x : ZMod n) (key : Fin k → ℕ) (π : Equiv.Perm (Fin k)) (τ oIn u : Bool)
    (t : ℕ) (j : Fin k) : Bool :=
  if key j = 0 ∧ cv_flips k (π.symm j).val t = 0 then oIn
  else if cv_P x key π τ t j = x then u else !u

/-- Outside the initial special case `key j = 0 ∧ cv_flips k (π.symm j).val t = 0` (negated by `h`), the position `cv_P x key π τ t j` takes the `else` branch: `cv_node x` applied to the starting offset `if key j = 1 then 0 else 1` plus `cv_g τ key j` of the activation count `cv_flips k (π.symm j).val t`. -/
theorem cv_P_else {n k : ℕ} (x : ZMod n) (key : Fin k → ℕ) (π : Equiv.Perm (Fin k)) (τ : Bool)
    (t : ℕ) (j : Fin k) (h : ¬ (key j = 0 ∧ cv_flips k (π.symm j).val t = 0)) :
    cv_P x key π τ t j =
      cv_node x ((if key j = 1 then 0 else 1) + cv_g τ key j (cv_flips k (π.symm j).val t)) :=
  ite_eq_right h

theorem cv_P_range {n k : ℕ} (x : ZMod n) (key : Fin k → ℕ) (π : Equiv.Perm (Fin k)) (τ : Bool)
    (t : ℕ) (l : Fin k) :
    cv_P x key π τ t l = x - 1 ∨ cv_P x key π τ t l = x ∨ cv_P x key π τ t l = x + 1 := by
  by_cases h : key l = 0 ∧ cv_flips k (π.symm l).val t = 0
  · exact Or.inl (ite_eq_left h)
  · rw [cv_P_else x key π τ t l h]
    exact Or.inr (cv_node_cases x _)

/-- A robot that has not moved yet and is not an `A` robot stands on its start node. -/
theorem cv_P_fresh {n k : ℕ} (x : ZMod n) (key : Fin k → ℕ) (π : Equiv.Perm (Fin k)) (τ : Bool)
    (t : ℕ) (l : Fin k) (hl : key l ≠ 0) (hf : cv_flips k (π.symm l).val t = 0) :
    cv_P x key π τ t l = cv_node x (if key l = 1 then 0 else 1) := by
  rw [cv_P_else x key π τ t l (fun h => hl h.1), hf]
  congr 1
  cases τ <;> simp [cv_g, hl]

/-- **Two robots on different nodes in every round.** -/
theorem cv_P_split {n k : ℕ} {x : ZMod n} (hx : x ≠ x + 1) (key : Fin k → ℕ)
    (π : Equiv.Perm (Fin k)) (τ : Bool) (j1 j0 j2 : Fin k) (hk1 : key j1 = 0) (hk0 : key j0 = 1)
    (hk2 : key j2 = 2) (h10 : (π.symm j1).val < (π.symm j0).val)
    (h02 : (π.symm j0).val < (π.symm j2).val) (t : ℕ) :
    ∃ i l, cv_P x key π τ t i ≠ cv_P x key π τ t l := by
  cases τ with
  | false =>
    refine ⟨j0, j2, ?_⟩
    rw [cv_P_else x key π false t j0 (by simp [hk0]), cv_P_else x key π false t j2 (by simp [hk2])]
    apply cv_node_ne hx
    simp only [cv_g, hk0, hk2]
    (try split_ifs) <;> omega
  | true =>
    by_cases hr : (π.symm j0).val < t % k
    · refine ⟨j1, j0, ?_⟩
      have f1 : cv_flips k (π.symm j1).val t = t / k + 1 := by
        unfold cv_flips; rw [ite_eq_left (by omega)]
      have f0 : cv_flips k (π.symm j0).val t = t / k + 1 := by
        unfold cv_flips; rw [ite_eq_left hr]
      rw [cv_P_else x key π true t j1 (by rw [f1]; simp),
        cv_P_else x key π true t j0 (by simp [hk0])]
      apply cv_node_ne hx
      have b1 : (if key j1 = 1 then 0 else 1) = 1 := by simp [hk1]
      have b0 : (if key j0 = 1 then 0 else 1) = 0 := by simp [hk0]
      rw [f1, f0, b1, b0]
      show (1 + (t / k + 1)) % 2 ≠ (0 + (t / k + 1)) % 2
      omega
    · refine ⟨j0, j2, ?_⟩
      have f0 : cv_flips k (π.symm j0).val t = t / k := by
        unfold cv_flips; rw [ite_eq_right hr, add_zero]
      have f2 : cv_flips k (π.symm j2).val t = t / k := by
        unfold cv_flips; rw [ite_eq_right (by omega), add_zero]
      rw [cv_P_else x key π true t j0 (by simp [hk0]),
        cv_P_else x key π true t j2 (by simp [hk2])]
      apply cv_node_ne hx
      rw [f0, f2]
      simp only [cv_g, hk0, hk2]
      (try split_ifs) <;> omega

/-- **The step**: the activated robot moves as the run says. -/
theorem cv_step {n : ℕ} (alg : RingProgram) {x : ZMod n} (hx : x ≠ x + 1)
    (key : Fin alg.robots → ℕ) (π : Equiv.Perm (Fin alg.robots)) (τ oIn u : Bool)
    (hIn : (sign oIn : ZMod n) * (alg.move n (cond oIn (cv_E n) (cv_E' n))).delta = 1)
    (hu : (sign u : ZMod n) * (alg.move n (cond u (cv_T n) (cv_T' n))).delta =
      if τ then 1 else 0)
    (hmono : ∀ i l, key i < key l → (π.symm i).val < (π.symm l).val)
    (j1 j0 j2 : Fin alg.robots) (hk1 : key j1 = 0) (hk0 : key j0 = 1) (hk2 : key j2 = 2)
    (hk : 1 < alg.robots) (t : ℕ) (j : Fin alg.robots)
    (hjt : (π.symm j).val = t % alg.robots) :
    cv_P x key π τ (t + 1) j =
      dest .none alg (cv_P x key π τ t) (cv_orient x key π τ oIn u t j) j := by
  have hf : cv_flips alg.robots (π.symm j).val (t + 1) =
      cv_flips alg.robots (π.symm j).val t + 1 := by
    rw [hjt]; exact cv_flips_self _ _ hk
  have hfj : cv_flips alg.robots (π.symm j).val t = t / alg.robots := by
    unfold cv_flips; rw [hjt, ite_eq_right (lt_irrefl _), add_zero]
  have hB := cv_P_split hx key π τ j1 j0 j2 hk1 hk0 hk2 (hmono _ _ (by omega))
    (hmono _ _ (by omega)) t
  have hne1 : ¬ (key j = 0 ∧ cv_flips alg.robots (π.symm j).val (t + 1) = 0) := by
    rw [hf]; omega
  unfold dest
  by_cases hi : key j = 0 ∧ cv_flips alg.robots (π.symm j).val t = 0
  · -- an `A` robot moves in
    have ht : t / alg.robots = 0 := by rw [← hfj]; exact hi.2
    have hfresh : ∀ l, key l ≠ 0 → cv_flips alg.robots (π.symm l).val t = 0 := by
      intro l hl
      have := hmono j l (by omega)
      unfold cv_flips
      rw [ite_eq_right (by omega), ht]
    have hP0 : cv_P x key π τ t j0 = x := by
      rw [cv_P_fresh x key π τ t j0 (by omega) (hfresh j0 (by omega)), hk0]
      simp [cv_node]
    have hP2 : cv_P x key π τ t j2 = x + 1 := by
      rw [cv_P_fresh x key π τ t j2 (by omega) (hfresh j2 (by omega)), hk2]
      simp [cv_node]
    have hPj : cv_P x key π τ t j = x - 1 := ite_eq_left hi
    have occ := cv_occ3 (cv_P_range x key π τ t) ⟨j, hPj⟩ ⟨j0, hP0⟩ ⟨j2, hP2⟩
    rw [show cv_orient x key π τ oIn u t j = oIn from ite_eq_left hi, hPj, cv_vIn occ oIn, hIn,
      cv_P_else x key π τ (t + 1) j hne1, hf, hi.2, hi.1]
    have hg : cv_g τ key j (0 + 1) = 1 := by cases τ <;> simp [cv_g, hi.1]
    rw [hg]
    simp [cv_node]
  · -- all robots on `x, x + 1`
    have hpair : ∀ l, cv_P x key π τ t l = x ∨ cv_P x key π τ t l = x + 1 := by
      intro l
      by_cases hl : key l = 0 ∧ cv_flips alg.robots (π.symm l).val t = 0
      · exfalso
        have hl2 := hl.2
        unfold cv_flips at hl2
        by_cases hkj : key j = 0
        · have hfj0 : cv_flips alg.robots (π.symm j).val t ≠ 0 := fun h => hi ⟨hkj, h⟩
          rw [hfj] at hfj0
          split_ifs at hl2
          omega
        · have hlt := hmono l j (by omega)
          rw [hjt] at hlt
          rw [ite_eq_left hlt] at hl2
          omega
      · rw [cv_P_else x key π τ t l hl]
        exact cv_node_cases x _
    obtain ⟨i, l, hil⟩ := hB
    have occ := cv_occ2 hpair i l hil
    have hPj := cv_P_else x key π τ t j hi
    rw [cv_P_else x key π τ (t + 1) j hne1, hf]
    rcases hpair j with hp | hp
    · rw [show cv_orient x key π τ oIn u t j = u by
          unfold cv_orient; rw [ite_eq_right hi, ite_eq_left hp],
        hp, cv_vT_x occ u, hu]
      cases τ
      · rw [show cv_g false key j (cv_flips alg.robots (π.symm j).val t + 1) =
            cv_g false key j (cv_flips alg.robots (π.symm j).val t) from rfl, ← hPj, hp]
        simp
      · rw [show cv_g true key j (cv_flips alg.robots (π.symm j).val t + 1) =
            cv_g true key j (cv_flips alg.robots (π.symm j).val t) + 1 from rfl,
          ← Nat.add_assoc, cv_node_succ hx, ← hPj, hp, ite_eq_left rfl]
        simp
    · have hpx : ¬ cv_P x key π τ t j = x := by rw [hp]; exact Ne.symm hx
      rw [show cv_orient x key π τ oIn u t j = !u by
          unfold cv_orient; rw [ite_eq_right hi, ite_eq_right hpx],
        hp, cv_vT_x1 occ u, sign_not, neg_mul, hu]
      cases τ
      · rw [show cv_g false key j (cv_flips alg.robots (π.symm j).val t + 1) =
            cv_g false key j (cv_flips alg.robots (π.symm j).val t) from rfl, ← hPj, hp]
        simp
      · rw [show cv_g true key j (cv_flips alg.robots (π.symm j).val t + 1) =
            cv_g true key j (cv_flips alg.robots (π.symm j).val t) + 1 from rfl,
          ← Nat.add_assoc, cv_node_succ hx, ← hPj, hp, ite_eq_right (Ne.symm hx)]
        simp

theorem cv_idle {n k : ℕ} (x : ZMod n) (key : Fin k → ℕ) (π : Equiv.Perm (Fin k)) (τ : Bool)
    (hk : 1 < k) (t : ℕ) (j : Fin k) (hj : (π.symm j).val ≠ t % k) :
    cv_P x key π τ (t + 1) j = cv_P x key π τ t j := by
  unfold cv_P
  rw [cv_flips_other k t _ hk (π.symm j).isLt hj]

theorem cv_P_zero {n k : ℕ} (x : ZMod n) (key : Fin k → ℕ) (π : Equiv.Perm (Fin k)) (τ : Bool)
    (s : Fin k → ZMod n) (K0 : ∀ j, key j = 0 → s j = x - 1) (K1 : ∀ j, key j = 1 → s j = x)
    (K2 : ∀ j, key j ≠ 0 → key j ≠ 1 → s j = x + 1) :
    cv_P x key π τ 0 = s := by
  funext j
  have f0 : cv_flips k (π.symm j).val 0 = 0 := by simp [cv_flips]
  by_cases a : key j = 0
  · rw [show cv_P x key π τ 0 j = x - 1 from ite_eq_left ⟨a, f0⟩, K0 j a]
  · rw [cv_P_fresh x key π τ 0 j a f0]
    by_cases b : key j = 1
    · rw [ite_eq_left b, K1 j b]; simp [cv_node]
    · rw [ite_eq_right b, K2 j a b]; simp [cv_node]

/-- **Three consecutive occupied nodes, case `Converge`** ([Navarra2025Oblivious] Theorem III.2 ii)). -/
theorem threeConsecutive_converge (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h4 : 4 ≤ w.n) (hc : Models.onThreeConsecutive (w.start alg.robots))
    (hin : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .fwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .bwd))
    (hT : (alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .fwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = -1 then 1 else 0) = .bwd) ∨
      (alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = -1 then 1 else 0) = .stay)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨x, hall, ⟨j1, hj1⟩, ⟨j0, hj0⟩, ⟨j2, hj2⟩⟩ := hc
  have h1 : (1 : ZMod w.n) ≠ 0 := by
    have : Fact (1 < w.n) := ⟨by omega⟩
    exact one_ne_zero
  have h2 : (2 : ZMod w.n) ≠ 0 := two_ne_zero_of_three_le (by omega)
  have hx : x ≠ x + 1 := fun h => h1 (by linear_combination -h)
  have hxm : x ≠ x - 1 := fun h => h1 (by linear_combination h)
  have h20 : x + 1 ≠ x := Ne.symm hx
  have h21 : x + 1 ≠ x - 1 := fun h => h2 (by linear_combination h)
  obtain ⟨key, K0, K1, K2, hk1, hk0, hk2⟩ : ∃ key : Fin alg.robots → ℕ,
      (∀ j, key j = 0 → w.start alg.robots j = x - 1) ∧
      (∀ j, key j = 1 → w.start alg.robots j = x) ∧
      (∀ j, key j ≠ 0 → key j ≠ 1 → w.start alg.robots j = x + 1) ∧
      key j1 = 0 ∧ key j0 = 1 ∧ key j2 = 2 := by
    refine ⟨cv_key (w.start alg.robots) x, fun j hj => ?_, fun j hj => ?_, fun j a b => ?_,
      ?_, ?_, ?_⟩
    · by_contra ha
      unfold cv_key at hj
      rw [ite_eq_right ha] at hj
      split_ifs at hj
    · unfold cv_key at hj
      split_ifs at hj with ha hb <;> omega
    · by_cases ha : w.start alg.robots j = x - 1
      · exact absurd (by unfold cv_key; rw [ite_eq_left ha]) a
      · by_cases hb : w.start alg.robots j = x
        · exact absurd (by unfold cv_key; rw [ite_eq_right ha, ite_eq_left hb]) b
        · rcases hall j with h | h | h
          · exact absurd h ha
          · exact absurd h hb
          · exact h
    · unfold cv_key; rw [ite_eq_left hj1]
    · unfold cv_key
      rw [ite_eq_right (show ¬ w.start alg.robots j0 = x - 1 by rw [hj0]; exact hxm), ite_eq_left hj0]
    · unfold cv_key
      rw [ite_eq_right (show ¬ w.start alg.robots j2 = x - 1 by rw [hj2]; exact h21),
        ite_eq_right (show ¬ w.start alg.robots j2 = x by rw [hj2]; exact h20)]
  obtain ⟨π, hmono⟩ : ∃ π : Equiv.Perm (Fin alg.robots),
      ∀ i l, key i < key l → (π.symm i).val < (π.symm l).val :=
    ⟨Tuple.sort key, cv_place_lt key⟩
  have p10 := hmono j1 j0 (by omega)
  have p02 := hmono j0 j2 (by omega)
  have hkk : 1 < alg.robots := by have := (π.symm j2).isLt; omega
  have hk0' : 0 < alg.robots := by omega
  obtain ⟨oIn, hIn⟩ : ∃ o : Bool,
      (sign o : ZMod w.n) * (alg.move w.n (cond o (cv_E w.n) (cv_E' w.n))).delta = 1 := by
    rcases hin with h | h
    · refine ⟨true, ?_⟩
      rw [show cond true (cv_E w.n) (cv_E' w.n) = cv_E w.n from rfl,
        show alg.move w.n (cv_E w.n) = .fwd from h]
      simp [sign, Move.delta]
    · refine ⟨false, ?_⟩
      rw [show cond false (cv_E w.n) (cv_E' w.n) = cv_E' w.n from rfl,
        show alg.move w.n (cv_E' w.n) = .bwd from h]
      simp [sign, Move.delta]
  obtain ⟨u, τ, hu⟩ : ∃ u τ : Bool,
      (sign u : ZMod w.n) * (alg.move w.n (cond u (cv_T w.n) (cv_T' w.n))).delta =
        if τ then 1 else 0 := by
    rcases hT with (h | h) | (h | h)
    · refine ⟨true, true, ?_⟩
      rw [show cond true (cv_T w.n) (cv_T' w.n) = cv_T w.n from rfl,
        show alg.move w.n (cv_T w.n) = .fwd from h]
      simp [sign, Move.delta]
    · refine ⟨false, true, ?_⟩
      rw [show cond false (cv_T w.n) (cv_T' w.n) = cv_T' w.n from rfl,
        show alg.move w.n (cv_T' w.n) = .bwd from h]
      simp [sign, Move.delta]
    · refine ⟨true, false, ?_⟩
      rw [show cond true (cv_T w.n) (cv_T' w.n) = cv_T w.n from rfl,
        show alg.move w.n (cv_T w.n) = .stay from h]
      simp [sign, Move.delta]
    · refine ⟨false, false, ?_⟩
      rw [show cond false (cv_T w.n) (cv_T' w.n) = cv_T' w.n from rfl,
        show alg.move w.n (cv_T' w.n) = .stay from h]
      simp [sign, Move.delta]
  refine ⟨{ pos := cv_P x key π τ
            active := cv_sched alg.robots hk0' π
            orient := cv_orient x key π τ oIn u
            start := cv_P_zero x key π τ _ K0 K1 K2
            step_active := fun t j hj => ?_
            step_idle := fun t j hj => ?_
            sched := ?_ }, ?_⟩
  · rw [hm]
    have hj' : j = π ⟨t % alg.robots, Nat.mod_lt _ hk0'⟩ := Set.mem_singleton_iff.mp hj
    exact cv_step alg hx key π τ oIn u hIn hu hmono j1 j0 j2 hk1 hk0 hk2 hkk t j
      (by rw [hj', Equiv.symm_apply_apply])
  · refine cv_idle x key π τ hkk t j fun h => hj ?_
    show j ∈ ({π _} : Set (Fin alg.robots))
    rw [Set.mem_singleton_iff, (Equiv.symm_apply_eq π).mp (Fin.ext (show (π.symm j).val =
      (⟨t % alg.robots, Nat.mod_lt _ hk0'⟩ : Fin alg.robots).val from h))]
  · rw [hs, ho]
    exact cv_sched_ok alg.robots hk0' π
  · refine not_gathers_of_forall fun t hg => ?_
    obtain ⟨i, l, hil⟩ := cv_P_split hx key π τ j1 j0 j2 hk1 hk0 hk2 p10 p02 t
    exact hil (hg i l)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
