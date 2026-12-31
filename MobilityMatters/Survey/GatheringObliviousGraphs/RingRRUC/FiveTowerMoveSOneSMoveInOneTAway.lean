module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.OtaPerm3
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.DupOtaModSucc

@[expose] public section

/-!
# The 5-ring tower start, the robot on 3 moves, a pair robot may stay: case OneSMoveInOneTAway

Piece of hub task 1428 (`RingRRUC.fiveTowerMoveS_oneSMoveIn`, [Navarra2025Oblivious] Theorem III.3,
p.5).  Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two robots on `0`,
at least one on `1` and exactly one on `3`; no multiplicity detection, sequential round robin (ONE
cyclic order for the whole run; orientation free per activation).  Views (frame `z`, node
`p + sign o * z`): `V1 = {0,1,3}`, `V2 = {0,2,4}` (pair robots; one of them stays, `hS`), `V3 = {0,2,3}`
(the robot on `3`, moves), centre `S = {-1,0,1}` (moves), ends `E = {0,1,2}`, `E' = {0,-1,-2}` (never
stay, can be sent inward), two adjacent `T = {0,1}`, `T' = {0,-1}`.

Case: exactly one robot on `1`; a robot on two adjacent nodes always moves away from the other node (`T` bwd, `T'` fwd).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## The adversary of this case

Round robin in the order: the robot on `1`, the robot on `3`, then every robot of the tower
(started on `0`).  The robot on `1` first stays (`V1`/`V2`), the robot on `3` goes to `2`, and
afterwards every robot walks the zigzag `0, 1, 2, 1, 0, …` one node per activation: a robot that
has been activated `N ≥ 1` times stands on `H (N + c)` (`c = 2` for the robot started on `1`,
`c = 1` for the robot started on `3`, `c = 0` for the tower), with `H = 0, 1, 2, 1` periodic.
The occupied nodes are then `{0,1,2}` (centre `S` or ends `E`/`E'` moved inward) or two adjacent
nodes of `{0,1,2}` where only the robot on `1` is activated (it steps away, `T` bwd / `T'` fwd).
Every configuration has two occupied nodes, so the run never gathers. -/

/-- The robot activated at round `t` by round robin in the order `π`. -/
def otaAct {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (t : ℕ) : Fin k :=
  π ⟨t % k, Nat.mod_lt t hk⟩

/-- If `q < k` and `t % k = q`, then the robot activated at round `t` by round robin in the order `π` is `π ⟨q, hq⟩`. -/
theorem otaAct_eq {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (t q : ℕ) (hq : q < k)
    (h : t % k = q) : otaAct hk π t = π ⟨q, hq⟩ := by
  unfold otaAct
  rw [show (⟨t % k, Nat.mod_lt t hk⟩ : Fin k) = ⟨q, hq⟩ from Fin.ext h]

/-- Conversely, if `otaAct hk π t = π ⟨q, hq⟩` for `q < k`, then `t % k = q`. -/
theorem otaAct_val {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (t q : ℕ) (hq : q < k)
    (h : otaAct hk π t = π ⟨q, hq⟩) : t % k = q := by
  unfold otaAct at h
  exact congrArg Fin.val (π.injective h)

/-- Round robin in the order `π`. -/
def otaSched (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) : Schedule.RoundSchedule (Fin k) :=
  fun t => {otaAct hk π t}

/-- When `axes.scheduler` is sequential and `axes.order` is round robin, the schedule `otaSched k hk π` (round robin in the order `π`) is allowed by `axes`. -/
theorem otaSched_allows (axes : GatherAxes) (hs : axes.scheduler = .sequential)
    (ho : axes.order = .roundRobin) (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    axes.scheduler.allows axes.order (otaSched k hk π) := by
  rw [hs, ho]
  refine ⟨⟨fun t => ⟨_, rfl⟩, ?_⟩, π, fun t j htj => ?_⟩
  · intro a t
    obtain ⟨t', ht', hmem⟩ := rrSchedule_fair k hk (π.symm a) t
    refine ⟨t', ht', ?_⟩
    simp only [rrSchedule, Set.mem_singleton_iff] at hmem
    simp only [otaSched, otaAct, Set.mem_singleton_iff]
    rw [← hmem]
    simp
  · have hj : (⟨t % k, Nat.mod_lt t hk⟩ : Fin k) = j := Fin.ext htj
    simp only [otaSched, otaAct, hj]

/-- A permutation with three prescribed first values. -/
theorem ota_perm3 {k : ℕ} (h3 : 3 ≤ k) (r a b : Fin k) (hra : r ≠ a) (hrb : r ≠ b)
    (hab : a ≠ b) :
    ∃ π : Equiv.Perm (Fin k), π ⟨0, by omega⟩ = r ∧ π ⟨1, by omega⟩ = a ∧ π ⟨2, by omega⟩ = b :=
  Shared.exists_perm_three_prescribed h3 r a b hra hrb hab

/-- The successor of the residue `t % k`: either `(t + 1) % k = t % k + 1`, or `t % k + 1 = k` and `(t + 1) % k = 0` (the residue wraps around). -/
theorem ota_mod_succ {k : ℕ} (hk : 0 < k) (t : ℕ) :
    (t + 1) % k = t % k + 1 ∨ ((t + 1) % k = 0 ∧ t % k + 1 = k) := by
  exact Shared.dupOtaModSucc hk t


/-- A robot's own orientation: the forward one if it reaches the target, else the backward one. -/
theorem ota_pick {β : Type*} [DecidableEq β] (f : Bool → β) (y : β) (h : ∃ o, f o = y) :
    f (decide (f true = y)) = y := by
  by_cases h1 : f true = y
  · simp [h1]
  · obtain ⟨o, ho⟩ := h
    cases o
    · simp [h1, ho]
    · exact absurd ho h1

/-- If both `u` and `v` are occupied by `c` and `u ≠ v`, then the configuration `c` is not gathered. -/
theorem ota_ng {n k : ℕ} (c : Fin k → ZMod n) (u v : ZMod n) (hu : ∃ j, c j = u)
    (hv : ∃ j, c j = v) (h : u ≠ v) : ¬ Gathered c := fun hg => by
  obtain ⟨i, hi⟩ := hu
  obtain ⟨j, hj⟩ := hv
  exact h (by rw [← hi, ← hj]; exact hg i j)

/-- The zigzag `0, 1, 2, 1` (period four) on the nodes `0, 1, 2`. -/
def otaH {n : ℕ} (m : ℕ) : ZMod n := if m % 4 = 0 then 0 else if m % 4 = 2 then 2 else 1

/-- The values of the zigzag `otaH` at `R`, `R + 1`, `R + 2` and `R + 3`, for each of the four cases `R % 4 = 0`, `R % 4 = 1`, `R % 4 = 2` and `R % 4 = 3`. -/
theorem otaH_cyc {n : ℕ} (R : ℕ) :
    (R % 4 = 0 → (otaH R : ZMod n) = 0 ∧ (otaH (R + 1) : ZMod n) = 1 ∧
      (otaH (R + 2) : ZMod n) = 2 ∧ (otaH (R + 3) : ZMod n) = 1) ∧
    (R % 4 = 1 → (otaH R : ZMod n) = 1 ∧ (otaH (R + 1) : ZMod n) = 2 ∧
      (otaH (R + 2) : ZMod n) = 1 ∧ (otaH (R + 3) : ZMod n) = 0) ∧
    (R % 4 = 2 → (otaH R : ZMod n) = 2 ∧ (otaH (R + 1) : ZMod n) = 1 ∧
      (otaH (R + 2) : ZMod n) = 0 ∧ (otaH (R + 3) : ZMod n) = 1) ∧
    (R % 4 = 3 → (otaH R : ZMod n) = 1 ∧ (otaH (R + 1) : ZMod n) = 0 ∧
      (otaH (R + 2) : ZMod n) = 1 ∧ (otaH (R + 3) : ZMod n) = 2) := by
  unfold otaH
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    rw [h, show (R + 1) % 4 = (R % 4 + 1) % 4 by omega, show (R + 2) % 4 = (R % 4 + 2) % 4 by omega,
      show (R + 3) % 4 = (R % 4 + 3) % 4 by omega, h] <;> simp

/-- The number of activations of the robot `j` before round `t` (round robin in the order `π`). -/
def otaN {k : ℕ} (π : Equiv.Perm (Fin k)) (t : ℕ) (j : Fin k) : ℕ :=
  t / k + if (π.symm j).val < t % k then 1 else 0

/-- If `π ⟨i, hi⟩ = j` with `i < k`, then the number of activations of `j` before round `t` is `t / k`, plus `1` exactly when `i < t % k`, i.e. when `j` has already been activated in the current round. -/
theorem otaN_of {k : ℕ} (π : Equiv.Perm (Fin k)) (t i : ℕ) (hi : i < k) (j : Fin k)
    (hj : π ⟨i, hi⟩ = j) : otaN π t j = t / k + if i < t % k then 1 else 0 := by
  subst hj
  simp [otaN]

/-- The number of activations of `j` before round `t + 1` is the number before round `t`, plus `1` exactly when `j` is the robot activated at round `t` (`otaAct hk π t`). -/
theorem otaN_succ {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (t : ℕ) (j : Fin k) :
    otaN π (t + 1) j = otaN π t j + if j = otaAct hk π t then 1 else 0 := by
  have hq := Nat.mod_lt t hk
  have hi := (π.symm j).isLt
  have hji : j = otaAct hk π t ↔ (π.symm j).val = t % k := by
    unfold otaAct
    rw [← Equiv.symm_apply_eq, Fin.ext_iff]
  have e := @Nat.succ_div t k
  unfold otaN
  rcases ota_mod_succ hk t with h1 | ⟨h1, h2⟩
  · rw [ite_eq_right (by rw [Nat.dvd_iff_mod_eq_zero, h1]; omega)] at e
    rw [e, h1]
    by_cases hj : (π.symm j).val = t % k
    · rw [ite_eq_left (hji.mpr hj)]
      split_ifs <;> omega
    · rw [ite_eq_right (fun h => hj (hji.mp h))]
      split_ifs <;> omega
  · rw [ite_eq_left (Nat.dvd_of_mod_eq_zero h1)] at e
    rw [e, h1]
    by_cases hj : (π.symm j).val = t % k
    · rw [ite_eq_left (hji.mpr hj)]
      split_ifs <;> omega
    · rw [ite_eq_right (fun h => hj (hji.mp h))]
      split_ifs <;> omega

/-- The run: the robot `a` (started on `1`), the robot `r` (started on `3`), the tower. -/
def otaPos {n k : ℕ} (π : Equiv.Perm (Fin k)) (a r : Fin k) (t : ℕ) (j : Fin k) : ZMod n :=
  if j = a then (if otaN π t j = 0 then 1 else otaH (otaN π t j + 2))
  else if j = r then (if otaN π t j = 0 then 3 else otaH (otaN π t j + 1))
  else otaH (otaN π t j)

/-! Finite facts on the ring of five nodes. -/

theorem ota_f3 : ∀ m, m = 5 →
    (∀ z : ZMod m, (if ((0 : ZMod m) + sign true * z = 0 ∨ (0 : ZMod m) + sign true * z = 1 ∨
      (0 : ZMod m) + sign true * z = 2) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) ∧
    (∀ z : ZMod m, (if ((0 : ZMod m) + sign false * z = 0 ∨ (0 : ZMod m) + sign false * z = 1 ∨
      (0 : ZMod m) + sign false * z = 2) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) ∧
    (∀ z : ZMod m, (if ((2 : ZMod m) + sign false * z = 0 ∨ (2 : ZMod m) + sign false * z = 1 ∨
      (2 : ZMod m) + sign false * z = 2) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) ∧
    (∀ z : ZMod m, (if ((2 : ZMod m) + sign true * z = 0 ∨ (2 : ZMod m) + sign true * z = 1 ∨
      (2 : ZMod m) + sign true * z = 2) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) ∧
    (∀ (o : Bool) (z : ZMod m), (if ((1 : ZMod m) + sign o * z = 0 ∨
      (1 : ZMod m) + sign o * z = 1 ∨ (1 : ZMod m) + sign o * z = 2) then 1 else 0 : ℕ) =
        if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) := by
  rintro m rfl
  decide

/-- Finite facts on the 5-ring for the views from node `1` with forward orientation: the occupancy indicator of the nodes `0, 1` from `1` is `1` exactly for `z = 0` or `z = -1`, and that of the nodes `1, 2` from `1` is `1` exactly for `z = 0` or `z = 1`. -/
theorem ota_f2 : ∀ m, m = 5 →
    (∀ z : ZMod m, (if ((1 : ZMod m) + sign true * z = 0 ∨ (1 : ZMod m) + sign true * z = 1)
      then 1 else 0 : ℕ) = if z = 0 ∨ z = -1 then 1 else 0) ∧
    (∀ z : ZMod m, (if ((1 : ZMod m) + sign true * z = 1 ∨ (1 : ZMod m) + sign true * z = 2)
      then 1 else 0 : ℕ) = if z = 0 ∨ z = 1 then 1 else 0) := by
  rintro m rfl
  decide

/-- Finite facts on the 5-ring for the start views: from node `1`, the backward view of the nodes `0, 1, 3` has indicator `1` exactly for `z = 0`, `z = 1` or `z = 3`, and the forward view of the same nodes exactly for `z = 0`, `z = 2` or `z = 4`; from node `3`, for either orientation, the view of the nodes `0, 1, 3` has indicator `1` exactly for `z = 0`, `z = 2` or `z = 3`. -/
theorem ota_fA : ∀ m, m = 5 →
    (∀ z : ZMod m, (if ((1 : ZMod m) + sign false * z = 0 ∨ (1 : ZMod m) + sign false * z = 1 ∨
      (1 : ZMod m) + sign false * z = 3) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) ∧
    (∀ z : ZMod m, (if ((1 : ZMod m) + sign true * z = 0 ∨ (1 : ZMod m) + sign true * z = 1 ∨
      (1 : ZMod m) + sign true * z = 3) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) ∧
    (∀ (o : Bool) (z : ZMod m), (if ((3 : ZMod m) + sign o * z = 0 ∨
      (3 : ZMod m) + sign o * z = 1 ∨ (3 : ZMod m) + sign o * z = 3) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) := by
  rintro m rfl
  decide

/-- On the 5-ring (`m = 5`), the distinctness facts `0 ≠ 3`, `1 ≠ 3`, `0 ≠ 1` and `1 ≠ 2` in `ZMod m`. -/
theorem ota_f_ne : ∀ m, m = 5 → (0 : ZMod m) ≠ 3 ∧ (1 : ZMod m) ≠ 3 ∧ (0 : ZMod m) ≠ 1 ∧
    (1 : ZMod m) ≠ 2 := by
  rintro m rfl
  decide

/-- **Three consecutive nodes `0, 1, 2`.**  An end goes inward, the centre goes either way. -/
theorem ota_m3 (alg : RingProgram) {n : ℕ} (h5 : n = 5) (c : Fin alg.robots → ZMod n)
    (hP : ∀ x, (x = 0 ∨ x = 1 ∨ x = 2) ↔ ∃ j, c j = x)
    (hSm : alg.move n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) ≠ .stay)
    (hIn : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .fwd ∨
      alg.move n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .bwd)
    (j : Fin alg.robots) :
    (c j = 0 → ∃ o, dest .none alg c o j = 1) ∧ (c j = 2 → ∃ o, dest .none alg c o j = 1) ∧
    (c j = 1 → ∃ o, dest .none alg c o j = 0) ∧ (c j = 1 → ∃ o, dest .none alg c o j = 2) := by
  obtain ⟨f0t, f0f, f2f, f2t, f1⟩ := ota_f3 n h5
  refine ⟨fun hj => ?_, fun hj => ?_, fun hj => ?_, fun hj => ?_⟩
  · rcases hIn with h | h
    · exact ⟨true, by rw [tower5_dest_of alg c _ hP j 0 hj true _ f0t _ h]; norm_num [Move.delta, sign]⟩
    · exact ⟨false, by rw [tower5_dest_of alg c _ hP j 0 hj false _ f0f _ h]; norm_num [Move.delta, sign]⟩
  · rcases hIn with h | h
    · exact ⟨false, by rw [tower5_dest_of alg c _ hP j 2 hj false _ f2f _ h]; norm_num [Move.delta, sign]⟩
    · exact ⟨true, by rw [tower5_dest_of alg c _ hP j 2 hj true _ f2t _ h]; norm_num [Move.delta, sign]⟩
  · cases hmv : alg.move n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) with
    | stay => exact absurd hmv hSm
    | fwd => exact ⟨false, by rw [tower5_dest_of alg c _ hP j 1 hj false _ (f1 false) _ hmv]; norm_num [Move.delta, sign]⟩
    | bwd => exact ⟨true, by rw [tower5_dest_of alg c _ hP j 1 hj true _ (f1 true) _ hmv]; norm_num [Move.delta, sign]⟩
  · cases hmv : alg.move n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) with
    | stay => exact absurd hmv hSm
    | fwd => exact ⟨true, by rw [tower5_dest_of alg c _ hP j 1 hj true _ (f1 true) _ hmv]; norm_num [Move.delta, sign]⟩
    | bwd => exact ⟨false, by rw [tower5_dest_of alg c _ hP j 1 hj false _ (f1 false) _ hmv]; norm_num [Move.delta, sign]⟩

/-- **Two adjacent nodes `0, 1`**: the robot on `1` steps away, to `2` (`T'` fwd). -/
theorem ota_m01 (alg : RingProgram) {n : ℕ} (h5 : n = 5) (c : Fin alg.robots → ZMod n)
    (hP : ∀ x, (x = 0 ∨ x = 1) ↔ ∃ j, c j = x)
    (hT : alg.move n (fun z => if z = 0 ∨ z = -1 then 1 else 0) = .fwd)
    (j : Fin alg.robots) (hj : c j = 1) : ∃ o, dest .none alg c o j = 2 :=
  ⟨true, by rw [tower5_dest_of alg c _ hP j 1 hj true _ (ota_f2 n h5).1 _ hT]; norm_num [Move.delta, sign]⟩

/-- **Two adjacent nodes `1, 2`**: the robot on `1` steps away, to `0` (`T` bwd). -/
theorem ota_m12 (alg : RingProgram) {n : ℕ} (h5 : n = 5) (c : Fin alg.robots → ZMod n)
    (hP : ∀ x, (x = 1 ∨ x = 2) ↔ ∃ j, c j = x)
    (hT : alg.move n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .bwd)
    (j : Fin alg.robots) (hj : c j = 1) : ∃ o, dest .none alg c o j = 0 :=
  ⟨true, by rw [tower5_dest_of alg c _ hP j 1 hj true _ (ota_f2 n h5).2 _ hT]; norm_num [Move.delta, sign]⟩

/-- **The start nodes `0, 1, 3`**: the robot on `1` may stay, the robot on `3` goes to `2`. -/
theorem ota_mA (alg : RingProgram) {n : ℕ} (h5 : n = 5) (c : Fin alg.robots → ZMod n)
    (hP : ∀ x, (x = 0 ∨ x = 1 ∨ x = 3) ↔ ∃ j, c j = x)
    (h3 : alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hS : (alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨
      alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (j : Fin alg.robots) :
    (c j = 1 → ∃ o, dest .none alg c o j = 1) ∧ (c j = 3 → ∃ o, dest .none alg c o j = 2) := by
  obtain ⟨fV1, fV2, fV3⟩ := ota_fA n h5
  refine ⟨fun hj => ?_, fun hj => ?_⟩
  · rcases hS with h | h
    · exact ⟨false, by rw [tower5_dest_of alg c _ hP j 1 hj false _ fV1 _ h]; norm_num [Move.delta, sign]⟩
    · exact ⟨true, by rw [tower5_dest_of alg c _ hP j 1 hj true _ fV2 _ h]; norm_num [Move.delta, sign]⟩
  · cases hmv : alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) with
    | stay => exact absurd hmv h3
    | fwd => exact ⟨false, by rw [tower5_dest_of alg c _ hP j 3 hj false _ (fV3 false) _ hmv]; norm_num [Move.delta, sign]⟩
    | bwd => exact ⟨true, by rw [tower5_dest_of alg c _ hP j 3 hj true _ (fV3 true) _ hmv]; norm_num [Move.delta, sign]⟩

/-- **The 5-ring tower start, case OneSMoveInOneTAway** ([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTowerMoveS_oneSMoveIn_oneTAway (axes : GatherAxes) (hm : axes.multiplicity = .none)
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
    (hb1 : ∀ i j, w.start alg.robots i = 1 → w.start alg.robots j = 1 → i = j)
    (hT : alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .bwd ∧ alg.move w.n (fun z => if z = 0 ∨ z = -1 then 1 else 0) = .fwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  -- the end-stay hypotheses are not needed in this case (ends are sent inward, `hIn`)
  have _unused := And.intro hE hE'
  obtain ⟨hall, ⟨i0, -, -, hi0, -⟩, ⟨a, ha⟩, ⟨r, hr⟩⟩ := hn
  obtain ⟨n03, n13, n01, n12⟩ := ota_f_ne w.n h5
  have hi0r : i0 ≠ r := fun h => n03 (by rw [← hi0, ← hr, h])
  have har : a ≠ r := fun h => n13 (by rw [← ha, ← hr, h])
  have hia : i0 ≠ a := fun h => n01 (by rw [← hi0, ← ha, h])
  have hk3 : 3 ≤ alg.robots := by
    have := r.isLt
    have := a.isLt
    have := i0.isLt
    have e1 : a.val ≠ r.val := fun h => har (Fin.ext h)
    have e2 : i0.val ≠ r.val := fun h => hi0r (Fin.ext h)
    have e3 : i0.val ≠ a.val := fun h => hia (Fin.ext h)
    omega
  have hk : 0 < alg.robots := by omega
  -- the order: `a` (on `1`), `r` (on `3`), then the tower, ending with `g`
  obtain ⟨π, hπ0, hπ1, hπ2⟩ := ota_perm3 hk3 a r i0 har (Ne.symm hia) (Ne.symm hi0r)
  set g := π ⟨alg.robots - 1, by omega⟩ with hg
  have hga : g ≠ a := fun h => by
    have : alg.robots - 1 = 0 := congrArg Fin.val (π.injective (h.trans hπ0.symm))
    omega
  have hgr : g ≠ r := fun h => by
    have : alg.robots - 1 = 1 := congrArg Fin.val (π.injective (h.trans hπ1.symm))
    omega
  have hidx : ∀ j, j ≠ a → j ≠ r → 2 ≤ (π.symm j).val := by
    intro j hja hjr
    by_contra hlt
    rcases (show (π.symm j).val = 0 ∨ (π.symm j).val = 1 by omega) with h | h
    · exact hja (((Equiv.symm_apply_eq π).mp (Fin.ext h : π.symm j = ⟨0, by omega⟩)).trans hπ0)
    · exact hjr (((Equiv.symm_apply_eq π).mp (Fin.ext h : π.symm j = ⟨1, by omega⟩)).trans hπ1)
  set act := otaAct hk π with hact_def
  set pos : ℕ → Fin alg.robots → ZMod w.n := otaPos π a r with hpos
  have hNa : ∀ t, otaN π t a = t / alg.robots + if 0 < t % alg.robots then 1 else 0 :=
    fun t => otaN_of π t 0 _ a hπ0
  have hNr : ∀ t, otaN π t r = t / alg.robots + if 1 < t % alg.robots then 1 else 0 :=
    fun t => otaN_of π t 1 _ r hπ1
  have hNi : ∀ t, otaN π t i0 = t / alg.robots + if 2 < t % alg.robots then 1 else 0 :=
    fun t => otaN_of π t 2 _ i0 hπ2
  have hNg : ∀ t, otaN π t g = t / alg.robots := fun t => by
    have := Nat.mod_lt t hk
    rw [otaN_of π t (alg.robots - 1) (by omega) g rfl, ite_eq_right (by omega), Nat.add_zero]
  have hpa : ∀ t, pos t a = if otaN π t a = 0 then 1 else otaH (otaN π t a + 2) := fun t => by
    simp [hpos, otaPos]
  have hpr : ∀ t, pos t r = if otaN π t r = 0 then 3 else otaH (otaN π t r + 1) := fun t => by
    simp [hpos, otaPos, Ne.symm har]
  have hpg : ∀ t j, j ≠ a → j ≠ r → pos t j = otaH (otaN π t j) := fun t j hja hjr => by
    simp [hpos, otaPos, hja, hjr]
  -- the occupied nodes at round `t`
  have occ : ∀ t x, (x = pos t a ∨ x = pos t r ∨ x = otaH (t / alg.robots) ∨
      (2 < t % alg.robots ∧ x = otaH (t / alg.robots + 1))) ↔ ∃ j, pos t j = x := by
    intro t x
    constructor
    · rintro (rfl | rfl | rfl | ⟨h2, rfl⟩)
      · exact ⟨a, rfl⟩
      · exact ⟨r, rfl⟩
      · exact ⟨g, by rw [hpg t g hga hgr, hNg]⟩
      · exact ⟨i0, by rw [hpg t i0 hia hi0r, hNi, ite_eq_left h2]⟩
    · rintro ⟨j, rfl⟩
      by_cases hja : j = a
      · left
        rw [hja]
      by_cases hjr : j = r
      · right; left
        rw [hjr]
      right; right
      have h2 := hidx j hja hjr
      rw [hpg t j hja hjr]
      unfold otaN
      by_cases hl : (π.symm j).val < t % alg.robots
      · rw [ite_eq_left hl]
        right
        exact ⟨by omega, rfl⟩
      · rw [ite_eq_right hl, Nat.add_zero]
        left
        rfl
  have hm3 := fun t hP => ota_m3 alg h5 (pos t) hP hSm hIn
  -- every activation has an orientation that follows the run, and no round is gathered
  have step : ∀ t, (∃ o, dest .none alg (pos t) o (act t) = pos (t + 1) (act t)) ∧
      ¬ Gathered (pos t) := by
    intro t
    have hqk := Nat.mod_lt t hk
    have hN1 : otaN π (t + 1) (act t) = otaN π t (act t) + 1 := by
      rw [otaN_succ hk π t (act t), ite_eq_left rfl]
    have hO := occ t
    obtain ⟨R, hR⟩ : ∃ R, t / alg.robots = R := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, t % alg.robots = q := ⟨_, rfl⟩
    rw [hR, hq] at hO
    have cyc := otaH_cyc (n := w.n) R
    rcases (show q = 0 ∨ q = 1 ∨ 2 ≤ q by omega) with rfl | rfl | hq2
    · -- the robot `a` is activated
      have hact : act t = a := by rw [hact_def, otaAct_eq hk π t 0 (by omega) hq]; exact hπ0
      have hNa' : otaN π t a = R := by rw [hNa, hR, hq]; simp
      have hNr' : otaN π t r = R := by rw [hNr, hR, hq]; simp
      have et : pos (t + 1) a = otaH (R + 3) := by
        have : otaN π (t + 1) a = R + 1 := by rw [← hact, hN1, hact, hNa']
        rw [hpa, this, ite_eq_right (by omega)]
      have hn2 : ¬ 2 < 0 := by omega
      rw [hact, et]
      rcases (show R = 0 ∨ (0 < R ∧ R % 4 = 0) ∨ R % 4 = 1 ∨ R % 4 = 2 ∨ R % 4 = 3 by omega) with
        h | ⟨h0, h⟩ | h | h | h
      · subst h
        obtain ⟨c0, -, -, c3⟩ := cyc.1 (by norm_num)
        have ea : pos t a = 1 := by rw [hpa, hNa']; simp
        have er : pos t r = 3 := by rw [hpr, hNr']; simp
        have hS' : ∀ x, (x = 0 ∨ x = 1 ∨ x = 3) ↔ ∃ j, pos t j = x := fun x => by
          rw [← hO x, ea, er, c0]
          constructor
          · rintro (rfl | rfl | rfl) <;> simp
          · rintro (rfl | rfl | rfl | ⟨_, rfl⟩) <;> first | omega | simp
        rw [c3]
        exact ⟨(ota_mA alg h5 _ hS' h3 hS a).1 ea,
          ota_ng _ 0 1 ((hS' 0).1 (by simp)) ((hS' 1).1 (by simp)) n01⟩
      · obtain ⟨c0, c1, c2, c3⟩ := cyc.1 h
        have ea : pos t a = 2 := by rw [hpa, hNa', ite_eq_right (by omega), c2]
        have er : pos t r = 1 := by rw [hpr, hNr', ite_eq_right (by omega), c1]
        have hS' : ∀ x, (x = 0 ∨ x = 1 ∨ x = 2) ↔ ∃ j, pos t j = x := fun x => by
          rw [← hO x, ea, er, c0]
          constructor
          · rintro (rfl | rfl | rfl) <;> simp
          · rintro (rfl | rfl | rfl | ⟨_, rfl⟩) <;> first | omega | simp
        rw [c3]
        exact ⟨(hm3 t hS' a).2.1 ea, ota_ng _ 0 1 ((hS' 0).1 (by simp)) ((hS' 1).1 (by simp)) n01⟩
      · obtain ⟨c0, c1, c2, c3⟩ := cyc.2.1 h
        have ea : pos t a = 1 := by rw [hpa, hNa', ite_eq_right (by omega), c2]
        have er : pos t r = 2 := by rw [hpr, hNr', ite_eq_right (by omega), c1]
        have hS' : ∀ x, (x = 1 ∨ x = 2) ↔ ∃ j, pos t j = x := fun x => by
          rw [← hO x, ea, er, c0]
          constructor
          · rintro (rfl | rfl) <;> simp
          · rintro (rfl | rfl | rfl | ⟨_, rfl⟩) <;> first | omega | simp
        rw [c3]
        exact ⟨ota_m12 alg h5 _ hS' hT.1 a ea,
          ota_ng _ 1 2 ((hS' 1).1 (by simp)) ((hS' 2).1 (by simp)) n12⟩
      · obtain ⟨c0, c1, c2, c3⟩ := cyc.2.2.1 h
        have ea : pos t a = 0 := by rw [hpa, hNa', ite_eq_right (by omega), c2]
        have er : pos t r = 1 := by rw [hpr, hNr', ite_eq_right (by omega), c1]
        have hS' : ∀ x, (x = 0 ∨ x = 1 ∨ x = 2) ↔ ∃ j, pos t j = x := fun x => by
          rw [← hO x, ea, er, c0]
          constructor
          · rintro (rfl | rfl | rfl) <;> simp
          · rintro (rfl | rfl | rfl | ⟨_, rfl⟩) <;> first | omega | simp
        rw [c3]
        exact ⟨(hm3 t hS' a).1 ea, ota_ng _ 0 1 ((hS' 0).1 (by simp)) ((hS' 1).1 (by simp)) n01⟩
      · obtain ⟨c0, c1, c2, c3⟩ := cyc.2.2.2 h
        have ea : pos t a = 1 := by rw [hpa, hNa', ite_eq_right (by omega), c2]
        have er : pos t r = 0 := by rw [hpr, hNr', ite_eq_right (by omega), c1]
        have hS' : ∀ x, (x = 0 ∨ x = 1) ↔ ∃ j, pos t j = x := fun x => by
          rw [← hO x, ea, er, c0]
          constructor
          · rintro (rfl | rfl) <;> simp
          · rintro (rfl | rfl | rfl | ⟨_, rfl⟩) <;> first | omega | simp
        rw [c3]
        exact ⟨ota_m01 alg h5 _ hS' hT.2 a ea,
          ota_ng _ 0 1 ((hS' 0).1 (by simp)) ((hS' 1).1 (by simp)) n01⟩
    · -- the robot `r` is activated
      have hact : act t = r := by rw [hact_def, otaAct_eq hk π t 1 (by omega) hq]; exact hπ1
      have hNa' : otaN π t a = R + 1 := by rw [hNa, hR, hq]; simp
      have hNr' : otaN π t r = R := by rw [hNr, hR, hq]; simp
      have ea0 : pos t a = otaH (R + 3) := by rw [hpa, hNa', ite_eq_right (by omega)]
      have et : pos (t + 1) r = otaH (R + 2) := by
        have : otaN π (t + 1) r = R + 1 := by rw [← hact, hN1, hact, hNr']
        rw [hpr, this, ite_eq_right (by omega)]
      have hn2 : ¬ 2 < 1 := by omega
      rw [hact, et]
      rcases (show R = 0 ∨ (0 < R ∧ R % 4 = 0) ∨ R % 4 = 1 ∨ R % 4 = 2 ∨ R % 4 = 3 by omega) with
        h | ⟨h0, h⟩ | h | h | h
      · subst h
        obtain ⟨c0, -, c2, c3⟩ := cyc.1 (by norm_num)
        have ea : pos t a = 1 := by rw [ea0, c3]
        have er : pos t r = 3 := by rw [hpr, hNr']; simp
        have hS' : ∀ x, (x = 0 ∨ x = 1 ∨ x = 3) ↔ ∃ j, pos t j = x := fun x => by
          rw [← hO x, ea, er, c0]
          constructor
          · rintro (rfl | rfl | rfl) <;> simp
          · rintro (rfl | rfl | rfl | ⟨_, rfl⟩) <;> first | omega | simp
        rw [c2]
        exact ⟨(ota_mA alg h5 _ hS' h3 hS r).2 er,
          ota_ng _ 0 1 ((hS' 0).1 (by simp)) ((hS' 1).1 (by simp)) n01⟩
      · obtain ⟨c0, c1, c2, c3⟩ := cyc.1 h
        have ea : pos t a = 1 := by rw [ea0, c3]
        have er : pos t r = 1 := by rw [hpr, hNr', ite_eq_right (by omega), c1]
        have hS' : ∀ x, (x = 0 ∨ x = 1) ↔ ∃ j, pos t j = x := fun x => by
          rw [← hO x, ea, er, c0]
          constructor
          · rintro (rfl | rfl) <;> simp
          · rintro (rfl | rfl | rfl | ⟨_, rfl⟩) <;> first | omega | simp
        rw [c2]
        exact ⟨ota_m01 alg h5 _ hS' hT.2 r er,
          ota_ng _ 0 1 ((hS' 0).1 (by simp)) ((hS' 1).1 (by simp)) n01⟩
      · obtain ⟨c0, c1, c2, c3⟩ := cyc.2.1 h
        have ea : pos t a = 0 := by rw [ea0, c3]
        have er : pos t r = 2 := by rw [hpr, hNr', ite_eq_right (by omega), c1]
        have hS' : ∀ x, (x = 0 ∨ x = 1 ∨ x = 2) ↔ ∃ j, pos t j = x := fun x => by
          rw [← hO x, ea, er, c0]
          constructor
          · rintro (rfl | rfl | rfl) <;> simp
          · rintro (rfl | rfl | rfl | ⟨_, rfl⟩) <;> first | omega | simp
        rw [c2]
        exact ⟨(hm3 t hS' r).2.1 er, ota_ng _ 0 1 ((hS' 0).1 (by simp)) ((hS' 1).1 (by simp)) n01⟩
      · obtain ⟨c0, c1, c2, c3⟩ := cyc.2.2.1 h
        have ea : pos t a = 1 := by rw [ea0, c3]
        have er : pos t r = 1 := by rw [hpr, hNr', ite_eq_right (by omega), c1]
        have hS' : ∀ x, (x = 1 ∨ x = 2) ↔ ∃ j, pos t j = x := fun x => by
          rw [← hO x, ea, er, c0]
          constructor
          · rintro (rfl | rfl) <;> simp
          · rintro (rfl | rfl | rfl | ⟨_, rfl⟩) <;> first | omega | simp
        rw [c2]
        exact ⟨ota_m12 alg h5 _ hS' hT.1 r er,
          ota_ng _ 1 2 ((hS' 1).1 (by simp)) ((hS' 2).1 (by simp)) n12⟩
      · obtain ⟨c0, c1, c2, c3⟩ := cyc.2.2.2 h
        have ea : pos t a = 2 := by rw [ea0, c3]
        have er : pos t r = 0 := by rw [hpr, hNr', ite_eq_right (by omega), c1]
        have hS' : ∀ x, (x = 0 ∨ x = 1 ∨ x = 2) ↔ ∃ j, pos t j = x := fun x => by
          rw [← hO x, ea, er, c0]
          constructor
          · rintro (rfl | rfl | rfl) <;> simp
          · rintro (rfl | rfl | rfl | ⟨_, rfl⟩) <;> first | omega | simp
        rw [c2]
        exact ⟨(hm3 t hS' r).1 er, ota_ng _ 0 1 ((hS' 0).1 (by simp)) ((hS' 1).1 (by simp)) n01⟩
    · -- a robot of the tower is activated
      have hja : act t ≠ a := by
        intro h
        have := otaAct_val hk π t 0 (by omega) (by rw [← hact_def, h, hπ0])
        omega
      have hjr : act t ≠ r := by
        intro h
        have := otaAct_val hk π t 1 (by omega) (by rw [← hact_def, h, hπ1])
        omega
      have hNj : otaN π t (act t) = R := by
        rw [otaN_of π t q (by omega) (act t) (by rw [hact_def, otaAct_eq hk π t q (by omega) hq]),
          hR, hq]
        simp
      have hNa' : otaN π t a = R + 1 := by rw [hNa, hR, hq, ite_eq_left (by omega)]
      have hNr' : otaN π t r = R + 1 := by rw [hNr, hR, hq, ite_eq_left (by omega)]
      have ea : pos t a = otaH (R + 3) := by rw [hpa, hNa', ite_eq_right (by omega)]
      have er : pos t r = otaH (R + 2) := by rw [hpr, hNr', ite_eq_right (by omega)]
      have ej : pos t (act t) = otaH R := by rw [hpg t _ hja hjr, hNj]
      have et : pos (t + 1) (act t) = otaH (R + 1) := by rw [hpg _ _ hja hjr, hN1, hNj]
      rw [et]
      rcases (show R % 4 = 0 ∨ R % 4 = 1 ∨ R % 4 = 2 ∨ R % 4 = 3 by omega) with h | h | h | h
      · obtain ⟨c0, c1, c2, c3⟩ := cyc.1 h
        have hS' : ∀ x, (x = 0 ∨ x = 1 ∨ x = 2) ↔ ∃ j, pos t j = x := fun x => by
          rw [← hO x, ea, er, c0, c1, c2, c3]
          constructor
          · rintro (rfl | rfl | rfl) <;> simp
          · rintro (rfl | rfl | rfl | ⟨_, rfl⟩) <;> first | omega | simp
        rw [c1]
        exact ⟨(hm3 t hS' _).1 (ej.trans c0),
          ota_ng _ 0 1 ((hS' 0).1 (by simp)) ((hS' 1).1 (by simp)) n01⟩
      · obtain ⟨c0, c1, c2, c3⟩ := cyc.2.1 h
        rw [c1]
        rcases (show q = 2 ∨ 2 < q by omega) with rfl | hq3
        · have hn2 : ¬ 2 < 2 := by omega
          have hS' : ∀ x, (x = 0 ∨ x = 1) ↔ ∃ j, pos t j = x := fun x => by
            rw [← hO x, ea, er, c0, c3, c2]
            constructor
            · rintro (rfl | rfl) <;> simp
            · rintro (rfl | rfl | rfl | ⟨_, rfl⟩) <;> first | omega | simp
          exact ⟨ota_m01 alg h5 _ hS' hT.2 _ (ej.trans c0),
            ota_ng _ 0 1 ((hS' 0).1 (by simp)) ((hS' 1).1 (by simp)) n01⟩
        · have hS' : ∀ x, (x = 0 ∨ x = 1 ∨ x = 2) ↔ ∃ j, pos t j = x := fun x => by
            rw [← hO x, ea, er, c0, c1, c2, c3]
            constructor
            · rintro (rfl | rfl | rfl) <;> simp [hq3]
            · rintro (rfl | rfl | rfl | ⟨_, rfl⟩) <;> first | omega | simp
          exact ⟨(hm3 t hS' _).2.2.2 (ej.trans c0),
            ota_ng _ 0 1 ((hS' 0).1 (by simp)) ((hS' 1).1 (by simp)) n01⟩
      · obtain ⟨c0, c1, c2, c3⟩ := cyc.2.2.1 h
        have hS' : ∀ x, (x = 0 ∨ x = 1 ∨ x = 2) ↔ ∃ j, pos t j = x := fun x => by
          rw [← hO x, ea, er, c0, c1, c2, c3]
          constructor
          · rintro (rfl | rfl | rfl) <;> simp
          · rintro (rfl | rfl | rfl | ⟨_, rfl⟩) <;> first | omega | simp
        rw [c1]
        exact ⟨(hm3 t hS' _).2.1 (ej.trans c0),
          ota_ng _ 0 1 ((hS' 0).1 (by simp)) ((hS' 1).1 (by simp)) n01⟩
      · obtain ⟨c0, c1, c2, c3⟩ := cyc.2.2.2 h
        rw [c1]
        rcases (show q = 2 ∨ 2 < q by omega) with rfl | hq3
        · have hn2 : ¬ 2 < 2 := by omega
          have hS' : ∀ x, (x = 1 ∨ x = 2) ↔ ∃ j, pos t j = x := fun x => by
            rw [← hO x, ea, er, c0, c3, c2]
            constructor
            · rintro (rfl | rfl) <;> simp
            · rintro (rfl | rfl | rfl | ⟨_, rfl⟩) <;> first | omega | simp
          exact ⟨ota_m12 alg h5 _ hS' hT.1 _ (ej.trans c0),
            ota_ng _ 1 2 ((hS' 1).1 (by simp)) ((hS' 2).1 (by simp)) n12⟩
        · have hS' : ∀ x, (x = 0 ∨ x = 1 ∨ x = 2) ↔ ∃ j, pos t j = x := fun x => by
            rw [← hO x, ea, er, c0, c1, c2, c3]
            constructor
            · rintro (rfl | rfl | rfl) <;> simp [hq3]
            · rintro (rfl | rfl | rfl | ⟨_, rfl⟩) <;> first | omega | simp
          exact ⟨(hm3 t hS' _).2.2.1 (ej.trans c0),
            ota_ng _ 0 1 ((hS' 0).1 (by simp)) ((hS' 1).1 (by simp)) n01⟩
  have hN0 : ∀ j, otaN π 0 j = 0 := fun j => by simp [otaN]
  refine ⟨⟨pos, otaSched alg.robots hk π,
    fun t j => decide (dest axes.multiplicity alg (pos t) true j = pos (t + 1) j), ?_, ?_, ?_,
    otaSched_allows axes hs ho _ hk π⟩, ?_⟩
  · funext j
    by_cases hja : j = a
    · rw [hja, hpa, hN0]
      simp [ha]
    by_cases hjr : j = r
    · rw [hjr, hpr, hN0]
      simp [hr]
    rw [hpg 0 j hja hjr, hN0]
    rcases hall j with h | h | h
    · rw [h]
      simp [otaH]
    · exact absurd (hb1 j a h ha) hja
    · exact absurd (hc1 j r h hr) hjr
  · intro t j hj
    simp only [otaSched, Set.mem_singleton_iff] at hj
    subst hj
    rw [hm]
    exact (ota_pick (fun o => dest .none alg (pos t) o (act t)) _ (step t).1).symm
  · intro t j hj
    simp only [otaSched, Set.mem_singleton_iff] at hj
    rw [hpos]
    unfold otaPos
    rw [otaN_succ hk π t j, ite_eq_right hj, Nat.add_zero]
  · apply not_gathers_of_forall
    intro t
    exact (step t).2

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
