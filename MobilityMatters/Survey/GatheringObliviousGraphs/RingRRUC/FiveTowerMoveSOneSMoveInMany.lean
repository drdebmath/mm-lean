module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.MnPlaceLt
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.MnSchedOkCommon

@[expose] public section

/-!
# The 5-ring tower start, the robot on 3 moves, a pair robot may stay: case OneSMoveInMany

Piece of hub task 1428 (`RingRRUC.fiveTowerMoveS_oneSMoveIn`, [Navarra2025Oblivious] Theorem III.3,
p.5).  Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two robots on `0`,
at least one on `1` and exactly one on `3`; no multiplicity detection, sequential round robin (ONE
cyclic order for the whole run; orientation free per activation).  Views (frame `z`, node
`p + sign o * z`): `V1 = {0,1,3}`, `V2 = {0,2,4}` (pair robots; one of them stays, `hS`), `V3 = {0,2,3}`
(the robot on `3`, moves), centre `S = {-1,0,1}` (moves), ends `E = {0,1,2}`, `E' = {0,-1,-2}` (never
stay, can be sent inward), two adjacent `T = {0,1}`, `T' = {0,-1}`.

Case: at least two robots on `1`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! helpers -/

/-- The destination of a robot at `p`, once its view is known as the function `V`. -/
theorem mn_dest_eq (alg : RingProgram) (c : Fin alg.robots → ZMod 5) (P : ZMod 5 → Prop)
    [DecidablePred P] (hP : ∀ x, P x ↔ ∃ j, c j = x) (j : Fin alg.robots) (p : ZMod 5)
    (hp : c j = p) (o : Bool) (V : ZMod 5 → ℕ)
    (hV : ∀ z, (if P (p + sign o * z) then 1 else 0) = V z) :
    dest .none alg c o j = p + sign o * (alg.move 5 V).delta := by
  unfold dest
  rw [tower5_view_indicator c P hP, hp, show (fun z => if P (p + sign o * z) then 1 else 0) = V from funext hV]

/-- For every orientation `o` and offset `z`, the indicator that the node `3 + sign o * z` is one of `0`, `1`, `3` equals the indicator that `z` is `0`, `2` or `3`. Thus a robot at `3` sees the occupied set `{0, 1, 3}` as the view with ones exactly at `0`, `2`, `3`, independently of `o`. -/
theorem mn_f3 : ∀ (o : Bool) (z : ZMod 5),
    (if ((3 : ZMod 5) + sign o * z = 0 ∨ (3 : ZMod 5) + sign o * z = 1 ∨
      (3 : ZMod 5) + sign o * z = 3) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0 := by
  decide

/-- For every orientation `o` and offset `z`, the indicator that the node `0 + sign o * z` is one of `4`, `0`, `1` equals the indicator that `z` is `-1`, `0` or `1`. Thus a robot at `0` sees the occupied set `{4, 0, 1}` as the centre view with ones exactly at `-1`, `0`, `1`, independently of `o`. -/
theorem mn_fS : ∀ (o : Bool) (z : ZMod 5),
    (if ((0 : ZMod 5) + sign o * z = 4 ∨ (0 : ZMod 5) + sign o * z = 0 ∨
      (0 : ZMod 5) + sign o * z = 1) then 1 else 0 : ℕ) =
      if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0 := by
  decide

/-- For a robot at `4` seeing the occupied set `{4, 0, 1}`: with orientation `true` the view has ones exactly at `z = 0`, `1` or `2`, and with orientation `false` it has ones exactly at `z = 0`, `-1` or `-2`. The conjunction records both orientation cases. -/
theorem mn_f4 : (∀ z : ZMod 5,
      (if ((4 : ZMod 5) + sign true * z = 4 ∨ (4 : ZMod 5) + sign true * z = 0 ∨
        (4 : ZMod 5) + sign true * z = 1) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) ∧
    (∀ z : ZMod 5,
      (if ((4 : ZMod 5) + sign false * z = 4 ∨ (4 : ZMod 5) + sign false * z = 0 ∨
        (4 : ZMod 5) + sign false * z = 1) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) := by
  decide

/-- For a robot at `1` seeing the occupied set `{4, 0, 1}`: with orientation `false` the view has ones exactly at `z = 0`, `1` or `2`, and with orientation `true` it has ones exactly at `z = 0`, `-1` or `-2`. The conjunction records both orientation cases, in the opposite order to `mn_f4`. -/
theorem mn_f1 : (∀ z : ZMod 5,
      (if ((1 : ZMod 5) + sign false * z = 4 ∨ (1 : ZMod 5) + sign false * z = 0 ∨
        (1 : ZMod 5) + sign false * z = 1) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) ∧
    (∀ z : ZMod 5,
      (if ((1 : ZMod 5) + sign true * z = 4 ∨ (1 : ZMod 5) + sign true * z = 0 ∨
        (1 : ZMod 5) + sign true * z = 1) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) := by
  decide

/-- **The robot on `3` can be sent to `4`** (its view is `V3` under both orientations). -/
theorem mn_to4 (alg : RingProgram) (c : Fin alg.robots → ZMod 5)
    (hP : ∀ x, (x = 0 ∨ x = 1 ∨ x = 3) ↔ ∃ j, c j = x)
    (h3 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (r : Fin alg.robots) (hr : c r = 3) : ∃ o, dest .none alg c o r = 4 := by
  cases hmv : alg.move 5 (fun z : ZMod 5 => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) with
  | stay => exact absurd hmv h3
  | fwd =>
    refine ⟨true, ?_⟩
    rw [mn_dest_eq alg c (fun x => x = 0 ∨ x = 1 ∨ x = 3) hP r 3 hr true
      (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) (fun z => mn_f3 true z), hmv]
    decide
  | bwd =>
    refine ⟨false, ?_⟩
    rw [mn_dest_eq alg c (fun x => x = 0 ∨ x = 1 ∨ x = 3) hP r 3 hr false
      (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) (fun z => mn_f3 false z), hmv]
    decide

/-- **One activation on three consecutive nodes `4, 0, 1`**: a centre robot can be sent to
either end (`hSm`), an end robot is sent to the centre (`hIn`). -/
theorem mn_dest (alg : RingProgram) (c : Fin alg.robots → ZMod 5)
    (hP : ∀ x, (x = 4 ∨ x = 0 ∨ x = 1) ↔ ∃ j, c j = x)
    (hSm : alg.move 5 (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) ≠ .stay)
    (hIn : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .fwd ∨
      alg.move 5 (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .bwd)
    (j : Fin alg.robots) (y : ZMod 5)
    (h : (c j = 0 ∧ (y = 4 ∨ y = 1)) ∨ ((c j = 4 ∨ c j = 1) ∧ y = 0)) :
    ∃ o, dest .none alg c o j = y := by
  rcases h with ⟨hc, hy⟩ | ⟨hc, rfl⟩
  · cases hmv : alg.move 5 (fun z : ZMod 5 => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) with
    | stay => exact absurd hmv hSm
    | fwd =>
      rcases hy with rfl | rfl
      · refine ⟨false, ?_⟩
        rw [mn_dest_eq alg c (fun x => x = 4 ∨ x = 0 ∨ x = 1) hP j 0 hc false
          (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) (fun z => mn_fS false z), hmv]
        decide
      · refine ⟨true, ?_⟩
        rw [mn_dest_eq alg c (fun x => x = 4 ∨ x = 0 ∨ x = 1) hP j 0 hc true
          (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) (fun z => mn_fS true z), hmv]
        decide
    | bwd =>
      rcases hy with rfl | rfl
      · refine ⟨true, ?_⟩
        rw [mn_dest_eq alg c (fun x => x = 4 ∨ x = 0 ∨ x = 1) hP j 0 hc true
          (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) (fun z => mn_fS true z), hmv]
        decide
      · refine ⟨false, ?_⟩
        rw [mn_dest_eq alg c (fun x => x = 4 ∨ x = 0 ∨ x = 1) hP j 0 hc false
          (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) (fun z => mn_fS false z), hmv]
        decide
  · rcases hc with hc | hc
    · rcases hIn with hm | hm
      · refine ⟨true, ?_⟩
        rw [mn_dest_eq alg c (fun x => x = 4 ∨ x = 0 ∨ x = 1) hP j 4 hc true
          (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) (fun z => mn_f4.1 z), hm]
        decide
      · refine ⟨false, ?_⟩
        rw [mn_dest_eq alg c (fun x => x = 4 ∨ x = 0 ∨ x = 1) hP j 4 hc false
          (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) (fun z => mn_f4.2 z), hm]
        decide
    · rcases hIn with hm | hm
      · refine ⟨false, ?_⟩
        rw [mn_dest_eq alg c (fun x => x = 4 ∨ x = 0 ∨ x = 1) hP j 1 hc false
          (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) (fun z => mn_f1.1 z), hm]
        decide
      · refine ⟨true, ?_⟩
        rw [mn_dest_eq alg c (fun x => x = 4 ∨ x = 0 ∨ x = 1) hP j 1 hc true
          (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) (fun z => mn_f1.2 z), hm]
        decide

/-- **The code of the node of the robot in place `m` at its activation number `j`** (`0` centre,
`4`, `1` the ends, `3` the start node of the robot on `3`).  Places: `0` the robot on `3`,
`1 … p-1` robots on `1`, `p` a robot on `0`, `p+1` a robot on `1`, `p+2 …` robots on `0`. -/
def mn_G (p m j : ℕ) : ℕ :=
  if m = 0 then (if j = 0 then 3 else if j % 4 = 1 then 4 else if j % 4 = 3 then 1 else 0)
  else if m < p then (if j = 0 then 1 else if j % 4 = 0 then 4 else if j % 4 = 2 then 1 else 0)
  else if m = p then (if j % 4 = 1 then 1 else if j % 4 = 3 then 4 else 0)
  else if m = p + 1 then (if j % 4 = 0 then 1 else if j % 4 = 2 then 4 else 0)
  else (if j % 4 = 1 then 4 else if j % 4 = 3 then 1 else 0)

/-- Except for the single starting case excluded by `h` (namely `m = 0` and `j = 0`), the code `mn_G p m j` is `0`, `1` or `4`: the centre or one of the two ends. By definition `mn_G p 0 0 = 3` is the only value outside this set. -/
theorem mn_G_v (p m j : ℕ) (h : m ≠ 0 ∨ j ≠ 0) :
    mn_G p m j = 0 ∨ mn_G p m j = 1 ∨ mn_G p m j = 4 := by
  unfold mn_G; split_ifs <;> omega

/-- If place `m` has code `0` at activation number `j`, then at its next activation `j + 1` the code `mn_G p m (j + 1)` is an end: `4` or `1`. No hypothesis on `p`, `m` or `j` is needed beyond the current code being `0`. -/
theorem mn_G_c (p m j : ℕ) (h : mn_G p m j = 0) :
    mn_G p m (j + 1) = 4 ∨ mn_G p m (j + 1) = 1 := by
  unfold mn_G at *; split_ifs at * <;> omega

/-- If place `m` has code `4` or `1` at activation number `j`, then at its next activation `j + 1` the code `mn_G p m (j + 1)` is `0`. No hypothesis on `p`, `m` or `j` is needed beyond the current code being an end. -/
theorem mn_G_e (p m j : ℕ) (h : mn_G p m j = 4 ∨ mn_G p m j = 1) :
    mn_G p m (j + 1) = 0 := by
  rcases h with h | h <;> unfold mn_G at h ⊢ <;> split_ifs at h ⊢ <;> omega

/-- Under `hp : 2 ≤ p`, the initial codes at activation number `0` are: `mn_G p 0 0 = 3`; `mn_G p m 0 = 1` for `0 < m` and `m < p`; `mn_G p p 0 = 0`; `mn_G p (p + 1) 0 = 1`; and `mn_G p m 0 = 0` for `p + 2 ≤ m`. The five implications record the initial placement of the places. -/
theorem mn_G0 (p m : ℕ) (hp : 2 ≤ p) :
    (m = 0 → mn_G p m 0 = 3) ∧ (0 < m → m < p → mn_G p m 0 = 1) ∧ (m = p → mn_G p m 0 = 0) ∧
    (m = p + 1 → mn_G p m 0 = 1) ∧ (p + 2 ≤ m → mn_G p m 0 = 0) := by
  unfold mn_G
  refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    split_ifs <;> omega

/-- The number of activations of place `m` before time `t` (round robin over `N` places). -/
def mn_jn (N : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, m => mn_jn N t m + if t % N = m then 1 else 0

/-- For positive `N`, stepping from `t` to `t + 1` either does not wrap: `(t + 1) % N = t % N + 1` and `(t + 1) / N = t / N`; or it wraps: `t % N + 1 = N`, `(t + 1) % N = 0` and `(t + 1) / N = t / N + 1`. Exactly one of the two cases holds. -/
theorem mn_divmod (N : ℕ) (hN : 0 < N) (t : ℕ) :
    ((t + 1) % N = t % N + 1 ∧ (t + 1) / N = t / N) ∨
    (t % N + 1 = N ∧ (t + 1) % N = 0 ∧ (t + 1) / N = t / N + 1) := by
  have hlt := Nat.mod_lt t hN
  by_cases hc : t % N + 1 < N
  · left
    have e : t + 1 = (t % N + 1) + N * (t / N) := by
      linarith [Nat.div_add_mod t N]
    refine ⟨?_, ?_⟩
    · rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    · rw [e, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt hc, zero_add]
  · right
    have hc' : t % N + 1 = N := by omega
    have e : t + 1 = 0 + N * (t / N + 1) := by
      rw [Nat.mul_add, mul_one]
      linarith [Nat.div_add_mod t N]
    refine ⟨hc', ?_, ?_⟩
    · rw [e, Nat.add_mul_mod_self_left, Nat.zero_mod]
    · rw [e, Nat.add_mul_div_left _ _ hN, Nat.zero_div, zero_add]

/-- Under `hN : 0 < N` and `hm : m < N`, the number of activations of place `m` before time `t`, `mn_jn N t m`, equals `t / N` when `t % N ≤ m` and `t / N + 1` when `t % N > m`. -/
theorem mn_jn_eq (N : ℕ) (hN : 0 < N) (t m : ℕ) (hm : m < N) :
    mn_jn N t m = if t % N ≤ m then t / N else t / N + 1 := by
  induction t with
  | zero => simp [mn_jn]
  | succ t ih =>
    simp only [mn_jn]
    rw [ih]
    have hlt := Nat.mod_lt t hN
    rcases mn_divmod N hN t with ⟨h1, h2⟩ | ⟨h0, h1, h2⟩
    · rw [h1, h2]; split_ifs <;> omega
    · rw [h1, h2]; split_ifs <;> omega

/-- Round robin in the order `π`. -/
abbrev mn_sched (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) : Schedule.RoundSchedule (Fin k) :=
  Shared.rr_sched k hk π

/-- For positive `k` and any permutation `π` of `Fin k`, the round-robin schedule `mn_sched k hk π`, which activates `π ⟨t % k, _⟩` at time `t`, is sequential (`Schedule.IsSequential`) and round-robin (`RoundRobin`). -/
theorem mn_sched_ok (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    Schedule.IsSequential (mn_sched k hk π) ∧ RoundRobin (mn_sched k hk π) :=
  Shared.rr_sched_ok k hk π

/-- The sorting order puts a robot of smaller key in an earlier place. -/
theorem mn_place_lt {k : ℕ} (key : Fin k → ℕ) (i j : Fin k) (h : key i < key j) :
    ((Tuple.sort key).symm i).val < ((Tuple.sort key).symm j).val := by
  exact Shared.sort_place_lt key i j h

/-- With `hp : 2 ≤ p`, `hpN : p + 3 ≤ N`, `hi : i < N`, `h0 : J = 0 → 1 ≤ i` and `hJ : J = 0`, some place `m < N` has code `4` at its activation number `if i ≤ m then J else J + 1` (so `0` when `i ≤ m` and `1` otherwise). The hypothesis `h0` excludes `i = 0` in the case `J = 0`. -/
theorem mn_occ4_J0 (N p J i : ℕ) (hp : 2 ≤ p) (hpN : p + 3 ≤ N) (hi : i < N)
    (h0 : J = 0 → 1 ≤ i) (hJ : J = 0) :
    ∃ m, m < N ∧ mn_G p m (if i ≤ m then J else J + 1) = 4 := by
  rcases (show i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i < p) ∨ i = p ∨ i = p + 1 ∨ i = p + 2 ∨ p + 3 ≤ i by omega)
    with hI | hI | hI | hI | hI | hI | hI
  · exact absurd (h0 hJ) (by omega)
  · refine ⟨0, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 0 by omega)]
    unfold mn_G; split_ifs <;> first | omega | contradiction
  · refine ⟨0, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 0 by omega)]
    unfold mn_G; split_ifs <;> first | omega | contradiction
  · refine ⟨0, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 0 by omega)]
    unfold mn_G; split_ifs <;> first | omega | contradiction
  · refine ⟨0, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 0 by omega)]
    unfold mn_G; split_ifs <;> first | omega | contradiction
  · refine ⟨0, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 0 by omega)]
    unfold mn_G; split_ifs <;> first | omega | contradiction
  · refine ⟨0, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 0 by omega)]
    unfold mn_G; split_ifs <;> first | omega | contradiction

theorem mn_occ4_Jm0 (N p J i : ℕ) (hp : 2 ≤ p) (hpN : p + 3 ≤ N) (hi : i < N)
    (_h0 : J = 0 → 1 ≤ i) (hJ : J % 4 = 0 ∧ J ≠ 0) :
    ∃ m, m < N ∧ mn_G p m (if i ≤ m then J else J + 1) = 4 := by
  rcases (show i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i < p) ∨ i = p ∨ i = p + 1 ∨ i = p + 2 ∨ p + 3 ≤ i by omega)
    with hI | hI | hI | hI | hI | hI | hI
  · refine ⟨1, by omega, ?_⟩
    rw [ite_eq_left (show i ≤ 1 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨0, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 0 by omega)]
    unfold mn_G; split_ifs <;> first | omega | contradiction
  · refine ⟨0, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 0 by omega)]
    unfold mn_G; split_ifs <;> first | omega | contradiction
  · refine ⟨0, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 0 by omega)]
    unfold mn_G; split_ifs <;> first | omega | contradiction
  · refine ⟨0, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 0 by omega)]
    unfold mn_G; split_ifs <;> first | omega | contradiction
  · refine ⟨0, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 0 by omega)]
    unfold mn_G; split_ifs <;> first | omega | contradiction
  · refine ⟨0, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 0 by omega)]
    unfold mn_G; split_ifs <;> first | omega | contradiction

theorem mn_occ4_Jm1 (N p J i : ℕ) (hp : 2 ≤ p) (hpN : p + 3 ≤ N) (hi : i < N)
    (_h0 : J = 0 → 1 ≤ i) (hJ : J % 4 = 1) :
    ∃ m, m < N ∧ mn_G p m (if i ≤ m then J else J + 1) = 4 := by
  rcases (show i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i < p) ∨ i = p ∨ i = p + 1 ∨ i = p + 2 ∨ p + 3 ≤ i by omega)
    with hI | hI | hI | hI | hI | hI | hI
  · refine ⟨0, by omega, ?_⟩
    rw [ite_eq_left (show i ≤ 0 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨p + 2, by omega, ?_⟩
    rw [ite_eq_left (show i ≤ p + 2 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨p + 2, by omega, ?_⟩
    rw [ite_eq_left (show i ≤ p + 2 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨p + 2, by omega, ?_⟩
    rw [ite_eq_left (show i ≤ p + 2 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨p + 2, by omega, ?_⟩
    rw [ite_eq_left (show i ≤ p + 2 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨p + 1, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ p + 1 by omega)]
    unfold mn_G; split_ifs <;> first | omega | contradiction
  · refine ⟨p + 1, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ p + 1 by omega)]
    unfold mn_G; split_ifs <;> first | omega | contradiction

theorem mn_occ4_Jm2 (N p J i : ℕ) (hp : 2 ≤ p) (hpN : p + 3 ≤ N) (_hi : i < N)
    (_h0 : J = 0 → 1 ≤ i) (hJ : J % 4 = 2) :
    ∃ m, m < N ∧ mn_G p m (if i ≤ m then J else J + 1) = 4 := by
  rcases (show i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i < p) ∨ i = p ∨ i = p + 1 ∨ i = p + 2 ∨ p + 3 ≤ i by omega)
    with hI | hI | hI | hI | hI | hI | hI
  · refine ⟨p + 1, by omega, ?_⟩
    rw [ite_eq_left (show i ≤ p + 1 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨p + 1, by omega, ?_⟩
    rw [ite_eq_left (show i ≤ p + 1 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨p + 1, by omega, ?_⟩
    rw [ite_eq_left (show i ≤ p + 1 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨p + 1, by omega, ?_⟩
    rw [ite_eq_left (show i ≤ p + 1 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨p, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ p by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨p, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ p by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨p, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ p by omega)]
    unfold mn_G; split_ifs <;> omega

theorem mn_occ4_Jm3 (N p J i : ℕ) (hp : 2 ≤ p) (hpN : p + 3 ≤ N) (_hi : i < N)
    (_h0 : J = 0 → 1 ≤ i) (hJ : J % 4 = 3) :
    ∃ m, m < N ∧ mn_G p m (if i ≤ m then J else J + 1) = 4 := by
  rcases (show i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i < p) ∨ i = p ∨ i = p + 1 ∨ i = p + 2 ∨ p + 3 ≤ i by omega)
    with hI | hI | hI | hI | hI | hI | hI
  · refine ⟨p, by omega, ?_⟩
    rw [ite_eq_left (show i ≤ p by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨p, by omega, ?_⟩
    rw [ite_eq_left (show i ≤ p by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨1, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 1 by omega)]
    unfold mn_G; split_ifs <;> first | omega | contradiction
  · refine ⟨1, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 1 by omega)]
    unfold mn_G; split_ifs <;> first | omega | contradiction
  · refine ⟨1, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 1 by omega)]
    unfold mn_G; split_ifs <;> first | omega | contradiction
  · refine ⟨1, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 1 by omega)]
    unfold mn_G; split_ifs <;> first | omega | contradiction
  · refine ⟨1, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 1 by omega)]
    unfold mn_G; split_ifs <;> first | omega | contradiction

/-- Some place shows the code `4` at every time after the first activation. -/
theorem mn_occ4 (N p J i : ℕ) (hp : 2 ≤ p) (hpN : p + 3 ≤ N) (hi : i < N) (h0 : J = 0 → 1 ≤ i) :
    ∃ m, m < N ∧ mn_G p m (if i ≤ m then J else J + 1) = 4 := by
  rcases (show J = 0 ∨ (J % 4 = 0 ∧ J ≠ 0) ∨ J % 4 = 1 ∨ J % 4 = 2 ∨ J % 4 = 3 by omega) with
    hJ | hJ | hJ | hJ | hJ
  · exact mn_occ4_J0 N p J i hp hpN hi h0 hJ
  · exact mn_occ4_Jm0 N p J i hp hpN hi h0 hJ
  · exact mn_occ4_Jm1 N p J i hp hpN hi h0 hJ
  · exact mn_occ4_Jm2 N p J i hp hpN hi h0 hJ
  · exact mn_occ4_Jm3 N p J i hp hpN hi h0 hJ

theorem mn_occ0_J0 (N p J i : ℕ) (hp : 2 ≤ p) (hpN : p + 3 ≤ N) (_hi : i < N)
    (h0 : J = 0 → 1 ≤ i) (hJ : J = 0) :
    ∃ m, m < N ∧ mn_G p m (if i ≤ m then J else J + 1) = 0 := by
  rcases (show i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i < p) ∨ i = p ∨ i = p + 1 ∨ i = p + 2 ∨ p + 3 ≤ i by omega)
    with hI | hI | hI | hI | hI | hI | hI
  · exact absurd (h0 hJ) (by omega)
  · refine ⟨p, by omega, ?_⟩
    rw [ite_eq_left (show i ≤ p by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨1, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 1 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨1, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 1 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨1, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 1 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨1, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 1 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨1, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 1 by omega)]
    unfold mn_G; split_ifs <;> omega

theorem mn_occ0_Jm0 (N p J i : ℕ) (hp : 2 ≤ p) (hpN : p + 3 ≤ N) (hi : i < N)
    (_h0 : J = 0 → 1 ≤ i) (hJ : J % 4 = 0 ∧ J ≠ 0) :
    ∃ m, m < N ∧ mn_G p m (if i ≤ m then J else J + 1) = 0 := by
  rcases (show i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i < p) ∨ i = p ∨ i = p + 1 ∨ i = p + 2 ∨ p + 3 ≤ i by omega)
    with hI | hI | hI | hI | hI | hI | hI
  · refine ⟨0, by omega, ?_⟩
    rw [ite_eq_left (show i ≤ 0 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨p, by omega, ?_⟩
    rw [ite_eq_left (show i ≤ p by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨1, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 1 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨1, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 1 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨1, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 1 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨1, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 1 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨1, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 1 by omega)]
    unfold mn_G; split_ifs <;> omega

theorem mn_occ0_Jm1 (N p J i : ℕ) (hp : 2 ≤ p) (hpN : p + 3 ≤ N) (hi : i < N)
    (_h0 : J = 0 → 1 ≤ i) (hJ : J % 4 = 1) :
    ∃ m, m < N ∧ mn_G p m (if i ≤ m then J else J + 1) = 0 := by
  rcases (show i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i < p) ∨ i = p ∨ i = p + 1 ∨ i = p + 2 ∨ p + 3 ≤ i by omega)
    with hI | hI | hI | hI | hI | hI | hI
  · refine ⟨1, by omega, ?_⟩
    rw [ite_eq_left (show i ≤ 1 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨0, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 0 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨0, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 0 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨0, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 0 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨0, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 0 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨0, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 0 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨0, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 0 by omega)]
    unfold mn_G; split_ifs <;> omega

theorem mn_occ0_Jm2 (N p J i : ℕ) (hp : 2 ≤ p) (hpN : p + 3 ≤ N) (hi : i < N)
    (_h0 : J = 0 → 1 ≤ i) (hJ : J % 4 = 2) :
    ∃ m, m < N ∧ mn_G p m (if i ≤ m then J else J + 1) = 0 := by
  rcases (show i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i < p) ∨ i = p ∨ i = p + 1 ∨ i = p + 2 ∨ p + 3 ≤ i by omega)
    with hI | hI | hI | hI | hI | hI | hI
  · refine ⟨0, by omega, ?_⟩
    rw [ite_eq_left (show i ≤ 0 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨p, by omega, ?_⟩
    rw [ite_eq_left (show i ≤ p by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨1, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 1 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨1, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 1 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨1, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 1 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨1, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 1 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨1, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 1 by omega)]
    unfold mn_G; split_ifs <;> omega

theorem mn_occ0_Jm3 (N p J i : ℕ) (hp : 2 ≤ p) (hpN : p + 3 ≤ N) (hi : i < N)
    (_h0 : J = 0 → 1 ≤ i) (hJ : J % 4 = 3) :
    ∃ m, m < N ∧ mn_G p m (if i ≤ m then J else J + 1) = 0 := by
  rcases (show i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i < p) ∨ i = p ∨ i = p + 1 ∨ i = p + 2 ∨ p + 3 ≤ i by omega)
    with hI | hI | hI | hI | hI | hI | hI
  · refine ⟨1, by omega, ?_⟩
    rw [ite_eq_left (show i ≤ 1 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨0, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 0 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨0, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 0 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨0, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 0 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨0, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 0 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨0, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 0 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨0, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 0 by omega)]
    unfold mn_G; split_ifs <;> omega

/-- Some place shows the code `0` at every time after the first activation. -/
theorem mn_occ0 (N p J i : ℕ) (hp : 2 ≤ p) (hpN : p + 3 ≤ N) (hi : i < N) (h0 : J = 0 → 1 ≤ i) :
    ∃ m, m < N ∧ mn_G p m (if i ≤ m then J else J + 1) = 0 := by
  rcases (show J = 0 ∨ (J % 4 = 0 ∧ J ≠ 0) ∨ J % 4 = 1 ∨ J % 4 = 2 ∨ J % 4 = 3 by omega) with
    hJ | hJ | hJ | hJ | hJ
  · exact mn_occ0_J0 N p J i hp hpN hi h0 hJ
  · exact mn_occ0_Jm0 N p J i hp hpN hi h0 hJ
  · exact mn_occ0_Jm1 N p J i hp hpN hi h0 hJ
  · exact mn_occ0_Jm2 N p J i hp hpN hi h0 hJ
  · exact mn_occ0_Jm3 N p J i hp hpN hi h0 hJ

theorem mn_occ1_J0 (N p J i : ℕ) (hp : 2 ≤ p) (hpN : p + 3 ≤ N) (_hi : i < N)
    (h0 : J = 0 → 1 ≤ i) (hJ : J = 0) :
    ∃ m, m < N ∧ mn_G p m (if i ≤ m then J else J + 1) = 1 := by
  rcases (show i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i < p) ∨ i = p ∨ i = p + 1 ∨ i = p + 2 ∨ p + 3 ≤ i by omega)
    with hI | hI | hI | hI | hI | hI | hI
  · exact absurd (h0 hJ) (by omega)
  · refine ⟨1, by omega, ?_⟩
    rw [ite_eq_left (show i ≤ 1 by omega)]
    unfold mn_G; split_ifs <;> first | omega | contradiction
  · refine ⟨p - 1, by omega, ?_⟩
    rw [ite_eq_left (show i ≤ p - 1 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨p + 1, by omega, ?_⟩
    rw [ite_eq_left (show i ≤ p + 1 by omega)]
    unfold mn_G; split_ifs <;> first | omega | contradiction
  · refine ⟨p, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ p by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨p, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ p by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨p, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ p by omega)]
    unfold mn_G; split_ifs <;> omega

theorem mn_occ1_Jm0 (N p J i : ℕ) (hp : 2 ≤ p) (hpN : p + 3 ≤ N) (_hi : i < N)
    (_h0 : J = 0 → 1 ≤ i) (hJ : J % 4 = 0 ∧ J ≠ 0) :
    ∃ m, m < N ∧ mn_G p m (if i ≤ m then J else J + 1) = 1 := by
  rcases (show i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i < p) ∨ i = p ∨ i = p + 1 ∨ i = p + 2 ∨ p + 3 ≤ i by omega)
    with hI | hI | hI | hI | hI | hI | hI
  · refine ⟨p + 1, by omega, ?_⟩
    rw [ite_eq_left (show i ≤ p + 1 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨p + 1, by omega, ?_⟩
    rw [ite_eq_left (show i ≤ p + 1 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨p + 1, by omega, ?_⟩
    rw [ite_eq_left (show i ≤ p + 1 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨p + 1, by omega, ?_⟩
    rw [ite_eq_left (show i ≤ p + 1 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨p, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ p by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨p, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ p by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨p, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ p by omega)]
    unfold mn_G; split_ifs <;> omega

theorem mn_occ1_Jm1 (N p J i : ℕ) (hp : 2 ≤ p) (hpN : p + 3 ≤ N) (_hi : i < N)
    (_h0 : J = 0 → 1 ≤ i) (hJ : J % 4 = 1) :
    ∃ m, m < N ∧ mn_G p m (if i ≤ m then J else J + 1) = 1 := by
  rcases (show i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i < p) ∨ i = p ∨ i = p + 1 ∨ i = p + 2 ∨ p + 3 ≤ i by omega)
    with hI | hI | hI | hI | hI | hI | hI
  · refine ⟨p, by omega, ?_⟩
    rw [ite_eq_left (show i ≤ p by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨p, by omega, ?_⟩
    rw [ite_eq_left (show i ≤ p by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨1, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 1 by omega)]
    unfold mn_G; split_ifs <;> first | omega | contradiction
  · refine ⟨1, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 1 by omega)]
    unfold mn_G; split_ifs <;> first | omega | contradiction
  · refine ⟨1, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 1 by omega)]
    unfold mn_G; split_ifs <;> first | omega | contradiction
  · refine ⟨1, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 1 by omega)]
    unfold mn_G; split_ifs <;> first | omega | contradiction
  · refine ⟨1, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 1 by omega)]
    unfold mn_G; split_ifs <;> first | omega | contradiction

theorem mn_occ1_Jm2 (N p J i : ℕ) (hp : 2 ≤ p) (hpN : p + 3 ≤ N) (hi : i < N)
    (_h0 : J = 0 → 1 ≤ i) (hJ : J % 4 = 2) :
    ∃ m, m < N ∧ mn_G p m (if i ≤ m then J else J + 1) = 1 := by
  rcases (show i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i < p) ∨ i = p ∨ i = p + 1 ∨ i = p + 2 ∨ p + 3 ≤ i by omega)
    with hI | hI | hI | hI | hI | hI | hI
  · refine ⟨1, by omega, ?_⟩
    rw [ite_eq_left (show i ≤ 1 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨0, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 0 by omega)]
    unfold mn_G; split_ifs <;> first | omega | contradiction
  · refine ⟨0, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 0 by omega)]
    unfold mn_G; split_ifs <;> first | omega | contradiction
  · refine ⟨0, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 0 by omega)]
    unfold mn_G; split_ifs <;> first | omega | contradiction
  · refine ⟨0, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 0 by omega)]
    unfold mn_G; split_ifs <;> first | omega | contradiction
  · refine ⟨0, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 0 by omega)]
    unfold mn_G; split_ifs <;> first | omega | contradiction
  · refine ⟨0, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ 0 by omega)]
    unfold mn_G; split_ifs <;> first | omega | contradiction

theorem mn_occ1_Jm3 (N p J i : ℕ) (hp : 2 ≤ p) (hpN : p + 3 ≤ N) (hi : i < N)
    (_h0 : J = 0 → 1 ≤ i) (hJ : J % 4 = 3) :
    ∃ m, m < N ∧ mn_G p m (if i ≤ m then J else J + 1) = 1 := by
  rcases (show i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i < p) ∨ i = p ∨ i = p + 1 ∨ i = p + 2 ∨ p + 3 ≤ i by omega)
    with hI | hI | hI | hI | hI | hI | hI
  · refine ⟨0, by omega, ?_⟩
    rw [ite_eq_left (show i ≤ 0 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨p + 2, by omega, ?_⟩
    rw [ite_eq_left (show i ≤ p + 2 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨p + 2, by omega, ?_⟩
    rw [ite_eq_left (show i ≤ p + 2 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨p + 2, by omega, ?_⟩
    rw [ite_eq_left (show i ≤ p + 2 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨p + 2, by omega, ?_⟩
    rw [ite_eq_left (show i ≤ p + 2 by omega)]
    unfold mn_G; split_ifs <;> omega
  · refine ⟨p + 1, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ p + 1 by omega)]
    unfold mn_G; split_ifs <;> first | omega | contradiction
  · refine ⟨p + 1, by omega, ?_⟩
    rw [ite_eq_right (show ¬ i ≤ p + 1 by omega)]
    unfold mn_G; split_ifs <;> first | omega | contradiction

/-- Some place shows the code `1` at every time after the first activation. -/
theorem mn_occ1 (N p J i : ℕ) (hp : 2 ≤ p) (hpN : p + 3 ≤ N) (hi : i < N) (h0 : J = 0 → 1 ≤ i) :
    ∃ m, m < N ∧ mn_G p m (if i ≤ m then J else J + 1) = 1 := by
  rcases (show J = 0 ∨ (J % 4 = 0 ∧ J ≠ 0) ∨ J % 4 = 1 ∨ J % 4 = 2 ∨ J % 4 = 3 by omega) with
    hJ | hJ | hJ | hJ | hJ
  · exact mn_occ1_J0 N p J i hp hpN hi h0 hJ
  · exact mn_occ1_Jm0 N p J i hp hpN hi h0 hJ
  · exact mn_occ1_Jm1 N p J i hp hpN hi h0 hJ
  · exact mn_occ1_Jm2 N p J i hp hpN hi h0 hJ
  · exact mn_occ1_Jm3 N p J i hp hpN hi h0 hJ
/-- **The 5-ring tower start, case OneSMoveInMany** ([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTowerMoveS_oneSMoveIn_many (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hS : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hc1 : ∀ i j, w.start alg.robots i = 3 → w.start alg.robots j = 3 → i = j)
    (hSm : alg.move w.n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) ≠ .stay)
    (hE : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) ≠ .stay) (hE' : alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) ≠ .stay)
    (hIn : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .fwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .bwd)
    (hb : ∃ i j, i ≠ j ∧ w.start alg.robots i = 1 ∧ w.start alg.robots j = 1) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨hall, ⟨a0, a1, ha01, ha0, ha1⟩, -, ⟨r, hr⟩⟩ := hn
  obtain ⟨b0, b1, hb01, hb0, hb1⟩ := hb
  rcases w with ⟨n, hn3, st⟩
  obtain rfl : n = 5 := h5
  have hall' : ∀ j, st alg.robots j = 0 ∨ st alg.robots j = 1 ∨ st alg.robots j = 3 := hall
  have ha0' : st alg.robots a0 = 0 := ha0
  have ha1' : st alg.robots a1 = 0 := ha1
  have hb0' : st alg.robots b0 = 1 := hb0
  have hb1' : st alg.robots b1 = 1 := hb1
  have hr' : st alg.robots r = 3 := hr
  have hc1' : ∀ i j, st alg.robots i = 3 → st alg.robots j = 3 → i = j := hc1
  have h3' : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay := h3
  have hSm' : alg.move 5 (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) ≠ .stay := hSm
  have hIn' : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .fwd ∨
      alg.move 5 (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .bwd := hIn
  clear hall ha0 ha1 hb0 hb1 hr hc1 h3 hSm hIn hS hE hE'
  have z03 : (0 : ZMod 5) ≠ 3 := by decide
  have z01 : (0 : ZMod 5) ≠ 1 := by decide
  have z13 : (1 : ZMod 5) ≠ 3 := by decide
  have hk : 0 < alg.robots := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  -- the keys of the order
  obtain ⟨key, hkey⟩ : ∃ key : Fin alg.robots → ℕ, ∀ j, key j =
      if st alg.robots j = 3 then 0 else if st alg.robots j = 1 then (if j = b0 then 3 else 1)
      else (if j = a0 then 2 else 4) := ⟨_, fun _ => rfl⟩
  have hkr : key r = 0 := by rw [hkey, ite_eq_left hr']
  have hka0 : key a0 = 2 := by rw [hkey, ha0', ite_eq_right z03, ite_eq_right z01, ite_eq_left rfl]
  have hka1 : key a1 = 4 := by rw [hkey, ha1', ite_eq_right z03, ite_eq_right z01, ite_eq_right (Ne.symm ha01)]
  have hkb0 : key b0 = 3 := by rw [hkey, hb0', ite_eq_right z13, ite_eq_left rfl, ite_eq_left rfl]
  have hkb1 : key b1 = 1 := by rw [hkey, hb1', ite_eq_right z13, ite_eq_left rfl, ite_eq_right (Ne.symm hb01)]
  have hk0 : ∀ j, key j = 0 → j = r := by
    intro j h
    by_cases h3 : st alg.robots j = 3
    · exact hc1' j r h3 hr'
    · rw [hkey, ite_eq_right h3] at h
      split_ifs at h
  have hk2 : ∀ j, key j = 2 → j = a0 := by
    intro j h
    rw [hkey] at h
    split_ifs at h <;> omega
  have hk3 : ∀ j, key j = 3 → j = b0 := by
    intro j h
    rw [hkey] at h
    split_ifs at h <;> omega
  have hkle : ∀ j, key j ≤ 4 := by
    intro j
    rw [hkey]
    split_ifs <;> omega
  have hst : ∀ j, (key j = 1 ∨ key j = 3 → st alg.robots j = 1) ∧
      (key j = 2 ∨ key j = 4 → st alg.robots j = 0) := by
    intro j
    rcases hall' j with h | h | h
    · have : key j = 2 ∨ key j = 4 := by
        rw [hkey, h, ite_eq_right z03, ite_eq_right z01]
        split_ifs <;> simp
      exact ⟨fun h' => by omega, fun _ => h⟩
    · have : key j = 1 ∨ key j = 3 := by
        rw [hkey, h, ite_eq_right z13, ite_eq_left rfl]
        split_ifs <;> simp
      exact ⟨fun _ => h, fun h' => by omega⟩
    · have : key j = 0 := by rw [hkey, ite_eq_left h]
      exact ⟨fun h' => by omega, fun h' => by omega⟩
  -- the order and the places
  obtain ⟨π, hmono⟩ : ∃ π : Equiv.Perm (Fin alg.robots),
      ∀ i l, key i < key l → (π.symm i).val < (π.symm l).val :=
    ⟨Tuple.sort key, mn_place_lt key⟩
  obtain ⟨plc, hplc⟩ : ∃ plc : Fin alg.robots → ℕ, ∀ j, plc j = (π.symm j).val :=
    ⟨_, fun _ => rfl⟩
  have plc_lt : ∀ j, plc j < alg.robots := fun j => by rw [hplc]; exact (π.symm j).isLt
  have plc_pi : ∀ m (hm : m < alg.robots), plc (π ⟨m, hm⟩) = m := by
    intro m hm; rw [hplc]; simp
  have plc_inj : ∀ i j, plc i = plc j → i = j := by
    intro i j h
    rw [hplc, hplc] at h
    exact π.symm.injective (Fin.ext h)
  have pmono : ∀ i l, key i < key l → plc i < plc l := by
    intro i l h; rw [hplc, hplc]; exact hmono i l h
  have Pr : plc r = 0 := by
    by_contra hne
    have h0 := plc_pi 0 hk
    have hj0 : π ⟨0, hk⟩ ≠ r := fun h => hne (by rw [← h, h0])
    have hlt : key r < key (π ⟨0, hk⟩) := by
      rw [hkr]
      by_contra hc
      exact hj0 (hk0 _ (by omega))
    have := pmono _ _ hlt
    omega
  obtain ⟨p, hp⟩ : ∃ p, plc a0 = p := ⟨_, rfl⟩
  have Pb0 : plc b0 = p + 1 := by
    have h1 : p < plc b0 := hp ▸ pmono a0 b0 (by rw [hka0, hkb0]; omega)
    by_contra hne
    have hlt : p + 1 < alg.robots := by have := plc_lt b0; omega
    have hj1 := plc_pi (p + 1) hlt
    have hkj := hkle (π ⟨p + 1, hlt⟩)
    rcases (show key (π ⟨p + 1, hlt⟩) < 2 ∨ key (π ⟨p + 1, hlt⟩) = 2 ∨
        key (π ⟨p + 1, hlt⟩) = 3 ∨ key (π ⟨p + 1, hlt⟩) = 4 by omega) with h | h | h | h
    · have := pmono (π ⟨p + 1, hlt⟩) a0 (by rw [hka0]; exact h)
      omega
    · have := hk2 _ h
      rw [this, hp] at hj1
      omega
    · have := hk3 _ h
      rw [this] at hj1
      exact hne hj1
    · have := pmono b0 (π ⟨p + 1, hlt⟩) (by rw [hkb0, h]; omega)
      omega
  have PK : ∀ j, (plc j = 0 ∧ st alg.robots j = 3) ∨
      (0 < plc j ∧ plc j < p ∧ st alg.robots j = 1) ∨ (plc j = p ∧ st alg.robots j = 0) ∨
      (plc j = p + 1 ∧ st alg.robots j = 1) ∨ (p + 2 ≤ plc j ∧ st alg.robots j = 0) := by
    intro j
    have hs := hst j
    have := hkle j
    rcases (show key j = 0 ∨ key j = 1 ∨ key j = 2 ∨ key j = 3 ∨ key j = 4 by omega) with
      h | h | h | h | h
    · have := hk0 j h
      subst this
      exact Or.inl ⟨Pr, hr'⟩
    · have e1 := pmono r j (by rw [hkr, h]; omega)
      have e2 := pmono j a0 (by rw [hka0, h]; omega)
      exact Or.inr (Or.inl ⟨by omega, by omega, hs.1 (Or.inl h)⟩)
    · have := hk2 j h
      subst this
      exact Or.inr (Or.inr (Or.inl ⟨hp, ha0'⟩))
    · have := hk3 j h
      subst this
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Pb0, hb0'⟩)))
    · have e1 := pmono b0 j (by rw [hkb0, h]; omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hs.2 (Or.inr h)⟩)))
  have hp2 : 2 ≤ p := by
    have e1 := pmono r b1 (by rw [hkr, hkb1]; omega)
    have e2 := pmono b1 a0 (by rw [hka0, hkb1]; omega)
    omega
  have hpN : p + 3 ≤ alg.robots := by
    have e1 := pmono b0 a1 (by rw [hka1, hkb0]; omega)
    have := plc_lt a1
    omega
  -- the positions
  obtain ⟨P, hPdef⟩ : ∃ P : ℕ → Fin alg.robots → ZMod 5, ∀ t j,
      P t j = ((mn_G p (plc j) (mn_jn alg.robots t (plc j)) : ℕ) : ZMod 5) :=
    ⟨_, fun _ _ => rfl⟩
  have hPt : ∀ t j, P t j = ((mn_G p (plc j)
      (if t % alg.robots ≤ plc j then t / alg.robots else t / alg.robots + 1) : ℕ) : ZMod 5) := by
    intro t j
    rw [hPdef, mn_jn_eq alg.robots hk t (plc j) (plc_lt j)]
  have hstart : ∀ j, P 0 j = st alg.robots j := by
    intro j
    rw [hPdef]
    simp only [mn_jn]
    have G0 := mn_G0 p (plc j) hp2
    rcases PK j with ⟨h1, h2⟩ | ⟨h1, h1', h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2, G0.1 h1]; simp
    · rw [h2, G0.2.1 h1 h1']; simp
    · rw [h2, G0.2.2.1 h1]; simp
    · rw [h2, G0.2.2.2.1 h1]; simp
    · rw [h2, G0.2.2.2.2 h1]; simp
  have h0 : ∀ t, 1 ≤ t → t / alg.robots = 0 → 1 ≤ t % alg.robots := by
    intro t ht h
    have := Nat.div_add_mod t alg.robots
    rw [h, mul_zero, zero_add] at this
    omega
  have hocc : ∀ t, 1 ≤ t → ∀ x : ZMod 5, (x = 4 ∨ x = 0 ∨ x = 1) ↔ ∃ j, P t j = x := by
    intro t ht x
    have hi := Nat.mod_lt t hk
    constructor
    · rintro (rfl | rfl | rfl)
      · obtain ⟨m, hm, hG⟩ := mn_occ4 alg.robots p _ _ hp2 hpN hi (h0 t ht)
        exact ⟨π ⟨m, hm⟩, by rw [hPt, plc_pi m hm, hG]; simp⟩
      · obtain ⟨m, hm, hG⟩ := mn_occ0 alg.robots p _ _ hp2 hpN hi (h0 t ht)
        exact ⟨π ⟨m, hm⟩, by rw [hPt, plc_pi m hm, hG]; simp⟩
      · obtain ⟨m, hm, hG⟩ := mn_occ1 alg.robots p _ _ hp2 hpN hi (h0 t ht)
        exact ⟨π ⟨m, hm⟩, by rw [hPt, plc_pi m hm, hG]; simp⟩
    · rintro ⟨j, rfl⟩
      rw [hPt]
      have hv : plc j ≠ 0 ∨
          (if t % alg.robots ≤ plc j then t / alg.robots else t / alg.robots + 1) ≠ 0 := by
        rcases Nat.eq_zero_or_pos (t / alg.robots) with hz | hz
        · have := h0 t ht hz
          split_ifs <;> omega
        · split_ifs <;> omega
      rcases mn_G_v p _ _ hv with h | h | h <;> rw [h] <;> simp
  -- the activations
  have hor0 : ∀ t, ∃ o, dest .none alg (P t) o (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩) =
      P (t + 1) (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩) := by
    intro t
    have hpj := plc_pi (t % alg.robots) (Nat.mod_lt _ hk)
    have hcur : P t (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩) =
        ((mn_G p (t % alg.robots) (t / alg.robots) : ℕ) : ZMod 5) := by
      rw [hPt, hpj, ite_eq_left (le_refl _)]
    have hnext : P (t + 1) (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩) =
        ((mn_G p (t % alg.robots) (t / alg.robots + 1) : ℕ) : ZMod 5) := by
      rw [hPdef, hpj]
      simp only [mn_jn, ↓reduceIte]
      rw [mn_jn_eq alg.robots hk t _ (Nat.mod_lt _ hk), ite_eq_left (le_refl _)]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · have hj : π ⟨0 % alg.robots, Nat.mod_lt _ hk⟩ = r := by
        apply plc_inj
        rw [hpj, Pr, Nat.zero_mod]
      have hP0 : P 0 = st alg.robots := funext hstart
      have hocc0 : ∀ x : ZMod 5, (x = 0 ∨ x = 1 ∨ x = 3) ↔ ∃ j, st alg.robots j = x := by
        intro x
        constructor
        · rintro (rfl | rfl | rfl)
          exacts [⟨a0, ha0'⟩, ⟨b0, hb0'⟩, ⟨r, hr'⟩]
        · rintro ⟨j, rfl⟩
          exact hall' j
      obtain ⟨o, ho⟩ := mn_to4 alg (st alg.robots) hocc0 h3' r hr'
      refine ⟨o, ?_⟩
      rw [hnext, hP0, hj, ho, Nat.zero_mod, Nat.zero_div]
      have : mn_G p 0 (0 + 1) = 4 := by simp [mn_G]
      rw [this]
      simp
    · have hv : t % alg.robots ≠ 0 ∨ t / alg.robots ≠ 0 := by
        rcases Nat.eq_zero_or_pos (t / alg.robots) with hz | hz
        · exact Or.inl (by have := h0 t ht hz; omega)
        · exact Or.inr (by omega)
      apply mn_dest alg (P t) (hocc t ht) hSm' hIn'
      rcases mn_G_v p _ _ hv with h | h | h
      · left
        refine ⟨by rw [hcur, h]; simp, ?_⟩
        rw [hnext]
        rcases mn_G_c p _ _ h with h' | h' <;> rw [h'] <;> simp
      · right
        exact ⟨Or.inr (by rw [hcur, h]; simp), by rw [hnext, mn_G_e p _ _ (Or.inr h)]; simp⟩
      · right
        exact ⟨Or.inl (by rw [hcur, h]; simp), by rw [hnext, mn_G_e p _ _ (Or.inl h)]; simp⟩
  choose orr hor using hor0
  refine ⟨{ pos := P
            active := mn_sched alg.robots hk π
            orient := fun t _ => orr t
            start := funext hstart
            step_active := fun t j hj => ?_
            step_idle := fun t j hj => ?_
            sched := ?_ }, ?_⟩
  · have hj' : j = π ⟨t % alg.robots, Nat.mod_lt _ hk⟩ := Set.mem_singleton_iff.mp hj
    subst hj'
    rw [hm]
    exact (hor t).symm
  · have hne : t % alg.robots ≠ plc j := by
      intro h
      apply hj
      show j ∈ ({π _} : Set (Fin alg.robots))
      rw [Set.mem_singleton_iff]
      apply plc_inj
      rw [plc_pi, h]
    show P (t + 1) j = P t j
    rw [hPdef, hPdef]
    simp only [mn_jn, ite_eq_right hne, add_zero]
  · rw [hs, ho]
    exact mn_sched_ok alg.robots hk π
  · refine not_gathers_of_forall fun t hg => ?_
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · have : P 0 a0 = P 0 r := hg a0 r
      rw [hstart, hstart, ha0', hr'] at this
      exact z03 this
    · obtain ⟨j1, h1⟩ := (hocc t ht 0).1 (Or.inr (Or.inl rfl))
      obtain ⟨j2, h2⟩ := (hocc t ht 1).1 (Or.inr (Or.inr rfl))
      have : P t j1 = P t j2 := hg j1 j2
      rw [h1, h2] at this
      exact z01 this

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
